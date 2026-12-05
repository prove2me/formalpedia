-- Prove2me | solution 1 for Hlawka290.bridge_moving_contact_23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:36:15.518198+00:00
-- url     : https://prove2.me/submissions/050ad046-264e-4b27-81a3-0a61ec7345f8

import Definitions.hex_92.hex_00.Def_Hlawka300MovingBernsteinCommon

set_option Elab.async false

section
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

def movingBernsteinMeanGainQ {n : ℕ} (gain : Fin n → Fin 7 → Fin 3 → ℚ)
    (r : Fin 7) (j : Fin 3) : ℚ :=
  (List.ofFn fun i : Fin n ↦ movingBernsteinWeightQ gain (i,r,j)).sum

def movingBernsteinMatrixFoldedQ (mean : Fin 7 → Fin 3 → ℚ)
    (a b : ℚ) (i j : Fin 8) : ℚ :=
  (List.ofFn fun r : Fin 7 ↦
    (List.ofFn fun l : Fin 3 ↦
      let u := movingContactFormQ a r l
      let v := movingContactFormQ b r l
      mean r l * (u i*v j+v i*u j)/2).sum).sum

theorem movingBernsteinMatrixQ_folded {n : ℕ} (gain : Fin n → Fin 7 → Fin 3 → ℚ)
    (a b : ℚ) (i j : Fin 8) :
    movingBernsteinMatrixQ gain a b i j =
      movingBernsteinMatrixFoldedQ (movingBernsteinMeanGainQ gain) a b i j := by
  unfold movingBernsteinMatrixQ movingBernsteinMatrixFoldedQ movingBernsteinMeanGainQ
  simp only [List.sum_ofFn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_div, ← Finset.sum_mul]


end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem contact300Cell23LoSlope (p : ℝ) (hpI : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0<contactRatioSlopeNumerator p (8417/10000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(8417/10000 : ℝ) := by norm_num
  let v0 : ℝ := (8417/10000 : ℝ)
  have h0 : (⟨(8417/10000:ℚ), (8417/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8417/10000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/387:ℚ), (250/773:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(1583/10000:ℚ), (1583/10000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5865257519089/10000000000000:ℚ), (5869301990297/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8417/10000:ℚ) (5865257519089,5869301990297)) (right:=powerIntervalFromScaled (8417/10000:ℚ) (5865257519089,5869301990297)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(25865257519089/10000000000000:ℚ), (25869301990297/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13592722856309/10000000000000:ℚ), (13598809083543/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25865257519089/10000000000000:ℚ) (13592722856309,13598121443118)) (right:=powerIntervalFromScaled (25869301990297/10000000000000:ℚ) (13593409335639,13598809083543)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(259646781/78125000000:ℚ), (3348073541/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1583/10000:ℚ) (33234787968,33480735410)) (right:=powerIntervalFromScaled (1583/10000:ℚ) (33234787968,33480735410)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(259646781/39062500000:ℚ), (3348073541/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(42633869442717/5000000000000:ℚ), (42752239648441/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) (right:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(8533420846137/1000000000000:ℚ), (42785720383851/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(3997425437633/2000000000000:ℚ), (10011505372671/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8533420846137/1000000000000:ℚ) (19987127188165,20005040970756)) (right:=powerIntervalFromScaled (42785720383851/5000000000000:ℚ) (20005057665100,20023010745342)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14259652180827/10000000000000:ℚ), (7133099818691/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) (right:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4753217393609/10000000000000:ℚ), (594424984891/1250000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13592722856309/5000000000000:ℚ), (13598809083543/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(1790608741819/2500000000000:ℚ), (7210490978921/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(11583/10000:ℚ), (11583/10000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5505651707017/10000000000000:ℚ), (2754089839997/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(1616908635263/2000000000000:ℚ), (4046578688263/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(523/250:ℚ), (262/125:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(3484173410413/5000000000000:ℚ), (139463038857/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8417/10000:ℚ) (6968346820826,6973151942850)) (right:=powerIntervalFromScaled (8417/10000:ℚ) (6968346820826,6973151942850)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(3801080912393/2000000000000:ℚ), (19046616502623/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13592722856309/10000000000000:ℚ) (19005404561965,19028753688654)) (right:=powerIntervalFromScaled (13598809083543/10000000000000:ℚ) (19023211394011,19046616502623)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(3658574644933/10000000000000:ℚ), (3669036310233/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(10497406181/500000000000:ℚ), (211501802959/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1583/10000:ℚ) (209948123620,211501802959)) (right:=powerIntervalFromScaled (1583/10000:ℚ) (209948123620,211501802959)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(10497406181/250000000000:ℚ), (211501802959/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-211501802959/5000000000000:ℚ), (-10497406181/250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(21288241638401/5000000000000:ℚ), (4285540279589/1000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3997425437633/2000000000000:ℚ) (42576483276802,42694584198115)) (right:=powerIntervalFromScaled (10011505372671/5000000000000:ℚ) (42736550389969,42855402795890)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-9935146667/1000000000000:ℚ), (-97979769141/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(4205896019271/5000000000000:ℚ), (8424436189361/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(602489134343/1000000000000:ℚ), (6074432114589/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(3658574644933/5000000000000:ℚ), (3669036310233/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(7415129059007/10000000000000:ℚ), (232419502723/312500000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(5994793103549/10000000000000:ℚ), (1504806090329/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(2833491057/5000000000000:ℚ), (497743819/62500000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Lo : (2833491057/5000000000000 : ℝ)≤v72 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Lo
  simp only [zero_sub] at h72Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Lo]

theorem contact300Cell23HiSlope (p : ℝ) (hpI : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : contactRatioSlopeNumerator p (8577/10000 : ℝ)<0 := by
  have hCap : 0≤(1:ℝ)-(8577/10000 : ℝ) := by norm_num
  let v0 : ℝ := (8577/10000 : ℝ)
  have h0 : (⟨(8577/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8577/10000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/387:ℚ), (250/773:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(1423/10000:ℚ), (1423/10000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6217365938507/10000000000000:ℚ), (6221184595569/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8577/10000:ℚ) (6217365938507,6221184595569)) (right:=powerIntervalFromScaled (8577/10000:ℚ) (6217365938507,6221184595569)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26217365938507/10000000000000:ℚ), (26221184595569/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(1706527127877/1250000000000:ℚ), (2731671948143/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26217365938507/10000000000000:ℚ) (13652217023016,13657716403301)) (right:=powerIntervalFromScaled (26221184595569/10000000000000:ℚ) (13652859270516,13658359740715)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(23895843793/10000000000000:ℚ), (24082942629/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1423/10000:ℚ) (23895843793,24082942629)) (right:=powerIntervalFromScaled (1423/10000:ℚ) (23895843793,24082942629)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(23895843793/5000000000000:ℚ), (24082942629/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(42633869442717/5000000000000:ℚ), (42752239648441/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) (right:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(4265776528651/500000000000:ℚ), (4277632259107/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(19985714044829/10000000000000:ℚ), (4004317651093/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4265776528651/500000000000:ℚ) (19985714044829,20003624731166)) (right:=powerIntervalFromScaled (4277632259107/500000000000:ℚ) (20003638286789,20021588255465)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14259652180827/10000000000000:ℚ), (7133099818691/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) (right:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4753217393609/10000000000000:ℚ), (594424984891/1250000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(1706527127877/625000000000:ℚ), (2731671948143/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(7282845790567/10000000000000:ℚ), (7331005436601/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(11423/10000:ℚ), (11423/10000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5429600228719/10000000000000:ℚ), (679011660241/1250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(256878866909/312500000000:ℚ), (2057189877999/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(523/250:ℚ), (262/125:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(7248881821741/10000000000000:ℚ), (113333344183/156250000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8577/10000:ℚ) (7248881821741,7253334027712)) (right:=powerIntervalFromScaled (8577/10000:ℚ) (7248881821741,7253334027712)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(19179843525719/10000000000000:ℚ), (600683049109/312500000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1706527127877/1250000000000:ℚ) (19179843525719,19203742435607)) (right:=powerIntervalFromScaled (2731671948143/2000000000000:ℚ) (19197901573357,19221857571488)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(1885583064691/5000000000000:ℚ), (1890874140341/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(167925817251/10000000000000:ℚ), (169240636879/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1423/10000:ℚ) (167925817251,169240636879)) (right:=powerIntervalFromScaled (1423/10000:ℚ) (167925817251,169240636879)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(167925817251/5000000000000:ℚ), (169240636879/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-169240636879/5000000000000:ℚ), (-167925817251/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(42570186032529/10000000000000:ℚ), (5356127704263/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19985714044829/10000000000000:ℚ) (42570186032529,42688257413086)) (right:=powerIntervalFromScaled (4004317651093/2000000000000:ℚ) (42730199068399,42849021634104)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-19877836187/2500000000000:ℚ), (-39190117031/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(8524383522991/10000000000000:ℚ), (853714815981/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(6208177065759/10000000000000:ℚ), (391161747329/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(1885583064691/2500000000000:ℚ), (1890874140341/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(3810356246413/5000000000000:ℚ), (119421998533/156250000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(1566079992157/2500000000000:ℚ), (98269490637/156250000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(-81070335009/10000000000000:ℚ), (-1433002841/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Hi : v72≤(-1433002841/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Hi
  simp only [zero_sub] at h72Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Hi]

theorem contact300Cell23MidLower : (11249009049/10000000000 : ℝ)≤(contactRatioNumerator (773/250 : ℝ) (8497/10000 : ℝ))/(contactRatioGap (773/250 : ℝ) (8497/10000 : ℝ)) := by
  have hCap : 0≤(1:ℝ)-(8497/10000 : ℝ) := by norm_num
  let v0 : ℝ := (773/250 : ℝ)
  have h0 : (⟨(773/250:ℚ), (773/250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (773/250:ℚ)
  let v2 : ℝ := (8497/10000 : ℝ)
  have h2 : (⟨(8497/10000:ℚ), (8497/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8497/10000:ℚ)
  let v4 : ℝ := (0 : ℝ)
  have h4 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v6 : ℝ := (1 : ℝ)
  have h6 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v8 : ℝ := (2 : ℝ)
  have h8 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v10 : ℝ := (3 : ℝ)
  have h10 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(250/773:ℚ), (250/773:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v6 - v2
  have h14 : (⟨(1503/10000:ℚ), (1503/10000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h2) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ v0
  have h16 : (⟨(6043510648203/10000000000000:ℚ), (3021755324103/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8497/10000:ℚ) (6043510648203,6043510648206)) (right:=powerIntervalFromScaled (8497/10000:ℚ) (6043510648203,6043510648206)) h2 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 + v8
  have h18 : (⟨(26043510648203/10000000000000:ℚ), (13021755324103/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h8) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v18 ^ v12
  have h20 : (⟨(6814179614599/5000000000000:ℚ), (6814179614601/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26043510648203/10000000000000:ℚ) (13628359229198,13628359229201)) (right:=powerIntervalFromScaled (13021755324103/5000000000000:ℚ) (13628359229199,13628359229202)) h18 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(14260251083/5000000000000:ℚ), (28520502169/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1503/10000:ℚ) (28520502166,28520502169)) (right:=powerIntervalFromScaled (1503/10000:ℚ) (28520502166,28520502169)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v8 * v22
  have h24 : (⟨(14260251083/2500000000000:ℚ), (28520502169/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ v0
  have h26 : (⟨(42633869442717/5000000000000:ℚ), (85267738885437/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85267738885434,85267738885437)) (right:=powerIntervalFromScaled (2:ℚ) (85267738885434,85267738885437)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v24 + v26
  have h28 : (⟨(42662389944883/5000000000000:ℚ), (3412991195591/400000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h26) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 ^ v12
  have h30 : (⟨(20004326081229/10000000000000:ℚ), (20004326081233/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42662389944883/5000000000000:ℚ) (20004326081229,20004326081232)) (right:=powerIntervalFromScaled (3412991195591/400000000000:ℚ) (20004326081230,20004326081233)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v10 ^ v12
  have h32 : (⟨(14266199637379/10000000000000:ℚ), (7133099818691/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14266199637379,14266199637382)) (right:=powerIntervalFromScaled (3:ℚ) (14266199637379,14266199637382)) h10 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v10
  have h34 : (⟨(2377699939563/5000000000000:ℚ), (594424984891/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h10 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v8 * v20
  have h36 : (⟨(6814179614599/2500000000000:ℚ), (6814179614601/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h20) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 - v30
  have h38 : (⟨(7252392377163/10000000000000:ℚ), (290095695087/400000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v8 - v2
  have h40 : (⟨(11503/10000:ℚ), (11503/10000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h8 h2) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v34 * v40
  have h42 : (⟨(2735068240479/5000000000000:ℚ), (5470136480961/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v20 - v42
  have h44 : (⟨(8158222748237/10000000000000:ℚ), (2039555687061/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v38
  have h46 : (⟨(5624504524819/5000000000000:ℚ), (11249009049667/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h46Lo : (5624504524819/5000000000000 : ℝ)≤v46 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46] at h46Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h46Lo]

theorem contact300Cell23MidUpper (p : ℝ) (hpI : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : (contactRatioNumerator p (8497/10000 : ℝ))/(contactRatioGap p (8497/10000 : ℝ))≤(11299466153/10000000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(8497/10000 : ℝ) := by norm_num
  let v0 : ℝ := (8497/10000 : ℝ)
  have h0 : (⟨(8497/10000:ℚ), (8497/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8497/10000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/387:ℚ), (250/773:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(1503/10000:ℚ), (1503/10000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3019787328711/5000000000000:ℚ), (3021755324103/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8497/10000:ℚ) (6039574657422,6043510648206)) (right:=powerIntervalFromScaled (8497/10000:ℚ) (6039574657422,6043510648206)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(13019787328711/5000000000000:ℚ), (13021755324103/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(2724448901231/2000000000000:ℚ), (6814179614601/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13019787328711/5000000000000:ℚ) (13622244506155,13627693065693)) (right:=powerIntervalFromScaled (13021755324103/5000000000000:ℚ) (13622909542968,13628359229202)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1132204809/400000000000:ℚ), (28520502169/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1503/10000:ℚ) (28305120225,28520502169)) (right:=powerIntervalFromScaled (1503/10000:ℚ) (28305120225,28520502169)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(1132204809/200000000000:ℚ), (28520502169/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(42633869442717/5000000000000:ℚ), (42752239648441/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) (right:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(21331087281471/2500000000000:ℚ), (4278076015061/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(19986381270503/10000000000000:ℚ), (5005564992423/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21331087281471/2500000000000:ℚ) (19986381270503,20004293418743)) (right:=powerIntervalFromScaled (4278076015061/500000000000:ℚ) (20004308531719,20022259969692)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14259652180827/10000000000000:ℚ), (7133099818691/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) (right:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4753217393609/10000000000000:ℚ), (594424984891/1250000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(2724448901231/1000000000000:ℚ), (6814179614601/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(3611114521309/5000000000000:ℚ), (7270337187901/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(11503/10000:ℚ), (11503/10000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(1366906491967/2500000000000:ℚ), (5470136480961/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(4076054012597/5000000000000:ℚ), (4080366630667/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 / v36
  have h44 : (⟨(11212833482827/10000000000000:ℚ), (5649733076297/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h42 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h44Hi : v44≤(5649733076297/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44] at h44Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h44Hi]

theorem contact300Cell23Rate (p : ℝ) (hpI : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (t : ℝ) (htI : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t) : |contactRatioRate p t|≤(705078409/10000000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-t := by
    have ht := htI.2
    norm_num at ht
    linarith only [ht]
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(125/387:ℚ), (250/773:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1423/10000:ℚ), (1583/10000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := t ^ p
  have h12 : (⟨(5865257519089/10000000000000:ℚ), (6221184595569/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8417/10000:ℚ) (5865257519089,5869301990297)) (right:=powerIntervalFromScaled (8577/10000:ℚ) (6217365938507,6221184595569)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v12 + v4
  have h14 : (⟨(25865257519089/10000000000000:ℚ), (26221184595569/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h4) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13592722856309/10000000000000:ℚ), (2731671948143/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25865257519089/10000000000000:ℚ) (13592722856309,13598121443118)) (right:=powerIntervalFromScaled (26221184595569/10000000000000:ℚ) (13652859270516,13658359740715)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v10 ^ p
  have h18 : (⟨(23895843793/10000000000000:ℚ), (3348073541/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1423/10000:ℚ) (23895843793,24082942629)) (right:=powerIntervalFromScaled (1583/10000:ℚ) (33234787968,33480735410)) h10 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(23895843793/5000000000000:ℚ), (3348073541/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(42633869442717/5000000000000:ℚ), (42752239648441/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) (right:=powerIntervalFromScaled (2:ℚ) (85267738885434,85504479296882)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v20 + v22
  have h24 : (⟨(4265776528651/500000000000:ℚ), (42785720383851/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h20 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 ^ v8
  have h26 : (⟨(19985714044829/10000000000000:ℚ), (10011505372671/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4265776528651/500000000000:ℚ) (19985714044829,20003624731166)) (right:=powerIntervalFromScaled (42785720383851/5000000000000:ℚ) (20005057665100,20023010745342)) h24 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v6 ^ v8
  have h28 : (⟨(14259652180827/10000000000000:ℚ), (7133099818691/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) (right:=powerIntervalFromScaled (3:ℚ) (14259652180827,14266199637382)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 / v6
  have h30 : (⟨(4753217393609/10000000000000:ℚ), (594424984891/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h28 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v16
  have h32 : (⟨(13592722856309/5000000000000:ℚ), (2731671948143/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h16) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v26
  have h34 : (⟨(1790608741819/2500000000000:ℚ), (7331005436601/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v4 - t
  have h36 : (⟨(11423/10000:ℚ), (11583/10000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 * v36
  have h38 : (⟨(5429600228719/10000000000000:ℚ), (2754089839997/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h36) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v16 - v38
  have h40 : (⟨(1616908635263/2000000000000:ℚ), (2057189877999/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := p - v2
  have h42 : (⟨(523/250:ℚ), (262/125:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t ^ v42
  have h44 : (⟨(3484173410413/5000000000000:ℚ), (113333344183/156250000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8417/10000:ℚ) (6968346820826,6973151942850)) (right:=powerIntervalFromScaled (8577/10000:ℚ) (7248881821741,7253334027712)) htI h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v16 ^ v42
  have h46 : (⟨(3801080912393/2000000000000:ℚ), (600683049109/312500000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13592722856309/10000000000000:ℚ) (19005404561965,19028753688654)) (right:=powerIntervalFromScaled (2731671948143/2000000000000:ℚ) (19197901573357,19221857571488)) h16 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v46
  have h48 : (⟨(362522029669/1000000000000:ℚ), (3816458631051/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h46 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v10 ^ v42
  have h50 : (⟨(167925817251/10000000000000:ℚ), (211501802959/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1423/10000:ℚ) (167925817251,169240636879)) (right:=powerIntervalFromScaled (1583/10000:ℚ) (209948123620,211501802959)) h10 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 * v50
  have h52 : (⟨(167925817251/5000000000000:ℚ), (211501802959/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h50) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v0 - v52
  have h54 : (⟨(-211501802959/5000000000000:ℚ), (-167925817251/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v26 ^ v42
  have h56 : (⟨(42570186032529/10000000000000:ℚ), (4285540279589/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19985714044829/10000000000000:ℚ) (42570186032529,42688257413086)) (right:=powerIntervalFromScaled (10011505372671/5000000000000:ℚ) (42736550389969,42855402795890)) h26 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v54 / v56
  have h58 : (⟨(-99366163351/10000000000000:ℚ), (-78368563259/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h56 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v48 + v30
  have h60 : (⟨(8378437690299/10000000000000:ℚ), (8571858510179/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_add h48 h30) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v60 * v34
  have h62 : (⟨(3000500754207/5000000000000:ℚ), (628403413399/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h34) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v4 * v48
  have h64 : (⟨(362522029669/500000000000:ℚ), (3816458631051/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h48) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v64 - v58
  have h66 : (⟨(7328809156639/10000000000000:ℚ), (7732283425453/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h58) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v40 * v66
  have h68 : (⟨(2962503702891/5000000000000:ℚ), (1272542015733/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h40 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v62 - v68
  have h70 : (⟨(-361708570251/10000000000000:ℚ), (22439170513/625000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h62 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v34
  have h72 : (⟨(1026009493209/2000000000000:ℚ), (1343591017787/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h34) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-705078408427/10000000000000:ℚ), (69985069453/1000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h74Lo : (-705078408427/10000000000000 : ℝ)≤v74 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.1
  have h74Hi : v74≤(69985069453/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72,v74] at h74Lo h74Hi
  simp only [zero_sub] at h74Lo h74Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  apply abs_le.mpr
  exact ⟨by nlinarith only [h74Lo],by nlinarith only [h74Hi]⟩

theorem contact300Cell23 (p : ℝ) (hpI : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    ∃ t∈Ioo (8417/10000 : ℝ) (8577/10000 : ℝ), IsLocalMax (cyclicRatio p) t ∧
      (11249009049/10000000000 : ℝ)≤cyclicRatio p t ∧ cyclicRatio p t≤(11305106781/10000000000 : ℝ) := by
  have hp0 : (773/250 : ℝ)≤p := by simpa using hpI.1
  have hp : 1<p := by linarith only [hp0]
  have hLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p (((8417/10000 : ℝ)+(8577/10000 : ℝ))/2) := by
    have a := contact300Cell23MidLower
    have b := cyclicRatio_monotone_exponent (by norm_num : 1<(773/250 : ℝ)) hp0
      (show (8497/10000 : ℝ)∈Icc (1/2:ℝ) 2 by constructor <;> norm_num)
    have midpoint : ((8417/10000 : ℝ)+(8577/10000 : ℝ))/2=(8497/10000 : ℝ) := by norm_num
    rw [midpoint]
    rw [contactRatio_eq (by norm_num : 1<(773/250 : ℝ)) (by norm_num : 0≤(8497/10000 : ℝ)) (by norm_num : (8497/10000 : ℝ)≤2)] at b
    exact a.trans b
  have hU : cyclicRatio p (((8417/10000 : ℝ)+(8577/10000 : ℝ))/2)≤(11299466153/10000000000 : ℝ) := by
    have midpoint : ((8417/10000 : ℝ)+(8577/10000 : ℝ))/2=(8497/10000 : ℝ) := by norm_num
    rw [midpoint,contactRatio_eq hp (by norm_num : 0≤(8497/10000 : ℝ)) (by norm_num : (8497/10000 : ℝ)≤2)]
    exact contact300Cell23MidUpper p hpI
  refine contact_of_certified_scalar_bounds (speed := (705078409/10000000000 : ℝ)) hp (by norm_num) (by norm_num) (by norm_num)
    (contact300Cell23LoSlope p hpI) (contact300Cell23HiSlope p hpI) hLo hU ?_ (by norm_num)
  intro s hs
  apply contact300Cell23Rate p hpI s
  constructor
  · simpa using hs.1
  · simpa using hs.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MatrixCertificate
namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option Elab.async false

def moving300BernsteinCell23CertifiedGain : Fin 12 → Fin 7 → Fin 3 → ℚ := ![![![(2004665959/10000000000:ℚ),(2004665959/10000000000:ℚ),(118018719/500000000:ℚ)],![(2004665959/10000000000:ℚ),(118018719/500000000:ℚ),(2004665959/10000000000:ℚ)],![(4459827/5000000000:ℚ),(28704751/2500000000:ℚ),(28704751/2500000000:ℚ)],![(118018719/500000000:ℚ),(2004665959/10000000000:ℚ),(2004665959/10000000000:ℚ)],![(28704751/2500000000:ℚ),(4459827/5000000000:ℚ),(28704751/2500000000:ℚ)],![(28704751/2500000000:ℚ),(28704751/2500000000:ℚ),(4459827/5000000000:ℚ)],![(904260423/10000000000:ℚ),(904260423/10000000000:ℚ),(904260423/10000000000:ℚ)]],![![(1917162217/10000000000:ℚ),(1917162217/10000000000:ℚ),(561670999/2500000000:ℚ)],![(1917162217/10000000000:ℚ),(561670999/2500000000:ℚ),(1917162217/10000000000:ℚ)],![(3375607/2500000000:ℚ),(72289289/5000000000:ℚ),(72289289/5000000000:ℚ)],![(561670999/2500000000:ℚ),(1917162217/10000000000:ℚ),(1917162217/10000000000:ℚ)],![(72289289/5000000000:ℚ),(3375607/2500000000:ℚ),(72289289/5000000000:ℚ)],![(72289289/5000000000:ℚ),(72289289/5000000000:ℚ),(3375607/2500000000:ℚ)],![(201648619/2500000000:ℚ),(201648619/2500000000:ℚ),(201648619/2500000000:ℚ)]],![![(1830458417/10000000000:ℚ),(1830458417/10000000000:ℚ),(267512107/1250000000:ℚ)],![(1830458417/10000000000:ℚ),(267512107/1250000000:ℚ),(1830458417/10000000000:ℚ)],![(781983/400000000:ℚ),(2782703/156250000:ℚ),(2782703/156250000:ℚ)],![(267512107/1250000000:ℚ),(1830458417/10000000000:ℚ),(1830458417/10000000000:ℚ)],![(2782703/156250000:ℚ),(781983/400000000:ℚ),(2782703/156250000:ℚ)],![(2782703/156250000:ℚ),(2782703/156250000:ℚ),(781983/400000000:ℚ)],![(72249401/1000000000:ℚ),(72249401/1000000000:ℚ),(72249401/1000000000:ℚ)]],![![(217453873/1250000000:ℚ),(217453873/1250000000:ℚ),(31876133/156250000:ℚ)],![(217453873/1250000000:ℚ),(31876133/156250000:ℚ),(217453873/1250000000:ℚ)],![(1709861/625000000:ℚ),(215743447/10000000000:ℚ),(215743447/10000000000:ℚ)],![(31876133/156250000:ℚ),(217453873/1250000000:ℚ),(217453873/1250000000:ℚ)],![(215743447/10000000000:ℚ),(1709861/625000000:ℚ),(215743447/10000000000:ℚ)],![(215743447/10000000000:ℚ),(215743447/10000000000:ℚ),(1709861/625000000:ℚ)],![(324841997/5000000000:ℚ),(324841997/5000000000:ℚ),(324841997/5000000000:ℚ)]],![![(1649666519/10000000000:ℚ),(1649666519/10000000000:ℚ),(1946118639/10000000000:ℚ)],![(1649666519/10000000000:ℚ),(1946118639/10000000000:ℚ),(1649666519/10000000000:ℚ)],![(37266611/10000000000:ℚ),(257948609/10000000000:ℚ),(257948609/10000000000:ℚ)],![(1946118639/10000000000:ℚ),(1649666519/10000000000:ℚ),(1649666519/10000000000:ℚ)],![(257948609/10000000000:ℚ),(37266611/10000000000:ℚ),(257948609/10000000000:ℚ)],![(257948609/10000000000:ℚ),(257948609/10000000000:ℚ),(37266611/10000000000:ℚ)],![(293166107/5000000000:ℚ),(293166107/5000000000:ℚ),(293166107/5000000000:ℚ)]],![![(31221833/200000000:ℚ),(31221833/200000000:ℚ),(1857786161/10000000000:ℚ)],![(31221833/200000000:ℚ),(1857786161/10000000000:ℚ),(31221833/200000000:ℚ)],![(49660771/10000000000:ℚ),(122063/4000000:ℚ),(122063/4000000:ℚ)],![(1857786161/10000000000:ℚ),(31221833/200000000:ℚ),(31221833/200000000:ℚ)],![(122063/4000000:ℚ),(49660771/10000000000:ℚ),(122063/4000000:ℚ)],![(122063/4000000:ℚ),(122063/4000000:ℚ),(49660771/10000000000:ℚ)],![(508821439/10000000000:ℚ),(508821439/10000000000:ℚ),(508821439/10000000000:ℚ)]],![![(737178451/5000000000:ℚ),(737178451/5000000000:ℚ),(110916557/625000000:ℚ)],![(737178451/5000000000:ℚ),(110916557/625000000:ℚ),(737178451/5000000000:ℚ)],![(1624261/250000000:ℚ),(178920973/5000000000:ℚ),(178920973/5000000000:ℚ)],![(110916557/625000000:ℚ),(737178451/5000000000:ℚ),(737178451/5000000000:ℚ)],![(178920973/5000000000:ℚ),(1624261/250000000:ℚ),(178920973/5000000000:ℚ)],![(178920973/5000000000:ℚ),(178920973/5000000000:ℚ),(1624261/250000000:ℚ)],![(436105723/10000000000:ℚ),(436105723/10000000000:ℚ),(436105723/10000000000:ℚ)]],![![(347459831/2500000000:ℚ),(347459831/2500000000:ℚ),(1696379803/10000000000:ℚ)],![(347459831/2500000000:ℚ),(1696379803/10000000000:ℚ),(347459831/2500000000:ℚ)],![(8366899/1000000000:ℚ),(416491647/10000000000:ℚ),(416491647/10000000000:ℚ)],![(1696379803/10000000000:ℚ),(347459831/2500000000:ℚ),(347459831/2500000000:ℚ)],![(416491647/10000000000:ℚ),(8366899/1000000000:ℚ),(416491647/10000000000:ℚ)],![(416491647/10000000000:ℚ),(416491647/10000000000:ℚ),(8366899/1000000000:ℚ)],![(371108173/10000000000:ℚ),(371108173/10000000000:ℚ),(371108173/10000000000:ℚ)]],![![(163480809/1250000000:ℚ),(163480809/1250000000:ℚ),(1622565939/10000000000:ℚ)],![(163480809/1250000000:ℚ),(1622565939/10000000000:ℚ),(163480809/1250000000:ℚ)],![(106266807/10000000000:ℚ),(240801727/5000000000:ℚ),(240801727/5000000000:ℚ)],![(1622565939/10000000000:ℚ),(163480809/1250000000:ℚ),(163480809/1250000000:ℚ)],![(240801727/5000000000:ℚ),(106266807/10000000000:ℚ),(240801727/5000000000:ℚ)],![(240801727/5000000000:ℚ),(240801727/5000000000:ℚ),(106266807/10000000000:ℚ)],![(39219561/1250000000:ℚ),(39219561/1250000000:ℚ),(39219561/1250000000:ℚ)]],![![(614310701/5000000000:ℚ),(614310701/5000000000:ℚ),(388226979/2500000000:ℚ)],![(614310701/5000000000:ℚ),(388226979/2500000000:ℚ),(614310701/5000000000:ℚ)],![(16662499/1250000000:ℚ),(553666143/10000000000:ℚ),(553666143/10000000000:ℚ)],![(388226979/2500000000:ℚ),(614310701/5000000000:ℚ),(614310701/5000000000:ℚ)],![(553666143/10000000000:ℚ),(16662499/1250000000:ℚ),(553666143/10000000000:ℚ)],![(553666143/10000000000:ℚ),(553666143/10000000000:ℚ),(16662499/1250000000:ℚ)],![(263661223/10000000000:ℚ),(263661223/10000000000:ℚ),(263661223/10000000000:ℚ)]],![![(288087071/2500000000:ℚ),(288087071/2500000000:ℚ),(1487142601/10000000000:ℚ)],![(288087071/2500000000:ℚ),(1487142601/10000000000:ℚ),(288087071/2500000000:ℚ)],![(10332029/625000000:ℚ),(63313979/1000000000:ℚ),(63313979/1000000000:ℚ)],![(1487142601/10000000000:ℚ),(288087071/2500000000:ℚ),(288087071/2500000000:ℚ)],![(63313979/1000000000:ℚ),(10332029/625000000:ℚ),(63313979/1000000000:ℚ)],![(63313979/1000000000:ℚ),(63313979/1000000000:ℚ),(10332029/625000000:ℚ)],![(8601271/400000000:ℚ),(8601271/400000000:ℚ),(8601271/400000000:ℚ)]],![![(539579189/5000000000:ℚ),(539579189/5000000000:ℚ),(7125021/50000000:ℚ)],![(539579189/5000000000:ℚ),(7125021/50000000:ℚ),(539579189/5000000000:ℚ)],![(50707523/2500000000:ℚ),(180107157/2500000000:ℚ),(180107157/2500000000:ℚ)],![(7125021/50000000:ℚ),(539579189/5000000000:ℚ),(539579189/5000000000:ℚ)],![(180107157/2500000000:ℚ),(50707523/2500000000:ℚ),(180107157/2500000000:ℚ)],![(180107157/2500000000:ℚ),(180107157/2500000000:ℚ),(50707523/2500000000:ℚ)],![(164090081/10000000000:ℚ),(164090081/10000000000:ℚ),(164090081/10000000000:ℚ)]]]

private def moving300BernsteinCell23CertifiedMean : Fin 7 → Fin 3 → ℚ :=
  ![![(122160032441/1440000000000:ℚ),(122160032441/1440000000000:ℚ),(96650904239/960000000000:ℚ)],![(122160032441/1440000000000:ℚ),(96650904239/960000000000:ℚ),(122160032441/1440000000000:ℚ)],![(-3053323589/1440000000000:ℚ),(-1156523701/90000000000:ℚ),(-1156523701/90000000000:ℚ)],![(96650904239/960000000000:ℚ),(122160032441/1440000000000:ℚ),(122160032441/1440000000000:ℚ)],![(-1156523701/90000000000:ℚ),(-3053323589/1440000000000:ℚ),(-1156523701/90000000000:ℚ)],![(-1156523701/90000000000:ℚ),(-1156523701/90000000000:ℚ),(-3053323589/1440000000000:ℚ)],![(90379073177/2880000000000:ℚ),(90379073177/2880000000000:ℚ),(90379073177/2880000000000:ℚ)]]

private theorem moving300BernsteinCell23CertifiedMeanEq : movingBernsteinMeanGainQ moving300BernsteinCell23CertifiedGain = moving300BernsteinCell23CertifiedMean := by
  have entry : ∀ r j, movingBernsteinMeanGainQ moving300BernsteinCell23CertifiedGain r j = moving300BernsteinCell23CertifiedMean r j := by decide +kernel
  exact funext fun r ↦ funext (entry r)

private def moving300BernsteinCell23CertifiedLeft : Fin 8 → Fin 8 → ℤ :=
  ![![(301930406:ℤ),(0:ℤ),(-1339303:ℤ),(-84100598:ℤ),(-142914739:ℤ),(-1339303:ℤ),(-142914739:ℤ),(-84100598:ℤ)],![(0:ℤ),(1310129175:ℤ),(663095106:ℤ),(-141575436:ℤ),(898260345:ℤ),(647034069:ℤ),(411868830:ℤ),(141575436:ℤ)],![(-1339303:ℤ),(663095106:ℤ),(939751685:ℤ),(1339303:ℤ),(276656579:ℤ),(713071601:ℤ),(226680085:ℤ),(0:ℤ)],![(-84100598:ℤ),(-141575436:ℤ),(1339303:ℤ),(301930406:ℤ),(1339303:ℤ),(-141575436:ℤ),(0:ℤ),(-84100598:ℤ)],![(-142914739:ℤ),(898260345:ℤ),(276656579:ℤ),(1339303:ℤ),(923690648:ℤ),(461845324:ℤ),(210619047:ℤ),(141575436:ℤ)],![(-1339303:ℤ),(647034069:ℤ),(713071601:ℤ),(-141575436:ℤ),(461845324:ℤ),(923690648:ℤ),(25430302:ℤ),(142914739:ℤ)],![(-142914739:ℤ),(411868830:ℤ),(226680085:ℤ),(0:ℤ),(210619047:ℤ),(25430302:ℤ),(437299132:ℤ),(142914739:ℤ)],![(-84100598:ℤ),(141575436:ℤ),(0:ℤ),(-84100598:ℤ),(141575436:ℤ),(142914739:ℤ),(142914739:ℤ),(301930406:ℤ)]]

private theorem moving300BernsteinCell23CertifiedLeftSymmetric : ∀ i j, moving300BernsteinCell23CertifiedLeft i j=moving300BernsteinCell23CertifiedLeft j i := by decide +kernel

private theorem moving300BernsteinCell23CertifiedLeftRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell23CertifiedGain (8417/10000:ℚ) (8417/10000:ℚ) i j-(moving300BernsteinCell23CertifiedLeft i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell23CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell23CertifiedLeftChecked :
    check 8 (fun i j => moving300BernsteinCell23CertifiedLeft i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell23CertifiedMiddle : Fin 8 → Fin 8 → ℤ :=
  ![![(299625531:ℤ),(0:ℤ),(-5753482:ℤ),(-82948160:ℤ),(-144261332:ℤ),(-5753482:ℤ),(-144261332:ℤ),(-82948160:ℤ)],![(0:ℤ),(1309646667:ℤ),(662453385:ℤ),(-138507850:ℤ),(895070952:ℤ),(647193282:ℤ),(414575715:ℤ),(138507850:ℤ)],![(-5753482:ℤ),(662453385:ℤ),(937645825:ℤ),(5753482:ℤ),(275192441:ℤ),(709070531:ℤ),(228575294:ℤ),(0:ℤ)],![(-82948160:ℤ),(-138507850:ℤ),(5753482:ℤ),(299625531:ℤ),(5753482:ℤ),(-138507850:ℤ),(0:ℤ),(-82948160:ℤ)],![(-144261332:ℤ),(895070952:ℤ),(275192441:ℤ),(5753482:ℤ),(922385723:ℤ),(461192861:ℤ),(213315191:ℤ),(138507850:ℤ)],![(-5753482:ℤ),(647193282:ℤ),(709070531:ℤ),(-138507850:ℤ),(461192861:ℤ),(922385723:ℤ),(27314770:ℤ),(144261332:ℤ)],![(-144261332:ℤ),(414575715:ℤ),(228575294:ℤ),(0:ℤ),(213315191:ℤ),(27314770:ℤ),(441890485:ℤ),(144261332:ℤ)],![(-82948160:ℤ),(138507850:ℤ),(0:ℤ),(-82948160:ℤ),(138507850:ℤ),(144261332:ℤ),(144261332:ℤ),(299625531:ℤ)]]

private theorem moving300BernsteinCell23CertifiedMiddleSymmetric : ∀ i j, moving300BernsteinCell23CertifiedMiddle i j=moving300BernsteinCell23CertifiedMiddle j i := by decide +kernel

private theorem moving300BernsteinCell23CertifiedMiddleRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell23CertifiedGain (8417/10000:ℚ) (8577/10000:ℚ) i j-(moving300BernsteinCell23CertifiedMiddle i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell23CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell23CertifiedMiddleChecked :
    check 8 (fun i j => moving300BernsteinCell23CertifiedMiddle i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell23CertifiedRight : Fin 8 → Fin 8 → ℤ :=
  ![![(297350619:ℤ),(0:ℤ),(-10121631:ℤ),(-81810704:ℤ),(-145609010:ℤ),(-10121631:ℤ),(-145609010:ℤ),(-81810704:ℤ)],![(0:ℤ),(1309318944:ℤ),(661887970:ℤ),(-135487380:ℤ),(891993995:ℤ),(647430974:ℤ),(417324949:ℤ),(135487380:ℤ)],![(-10121631:ℤ),(661887970:ℤ),(935692579:ℤ),(10121631:ℤ),(273804609:ℤ),(705180813:ℤ),(230511766:ℤ),(0:ℤ)],![(-81810704:ℤ),(-135487380:ℤ),(10121631:ℤ),(297350619:ℤ),(10121631:ℤ),(-135487380:ℤ),(0:ℤ),(-81810704:ℤ)],![(-145609010:ℤ),(891993995:ℤ),(273804609:ℤ),(10121631:ℤ),(921235583:ℤ),(460617791:ℤ),(216054770:ℤ),(135487380:ℤ)],![(-10121631:ℤ),(647430974:ℤ),(705180813:ℤ),(-135487380:ℤ),(460617791:ℤ),(921235583:ℤ),(29241587:ℤ),(145609010:ℤ)],![(-145609010:ℤ),(417324949:ℤ),(230511766:ℤ),(0:ℤ),(216054770:ℤ),(29241587:ℤ),(446566536:ℤ),(145609010:ℤ)],![(-81810704:ℤ),(135487380:ℤ),(0:ℤ),(-81810704:ℤ),(135487380:ℤ),(145609010:ℤ),(145609010:ℤ),(297350619:ℤ)]]

private theorem moving300BernsteinCell23CertifiedRightSymmetric : ∀ i j, moving300BernsteinCell23CertifiedRight i j=moving300BernsteinCell23CertifiedRight j i := by decide +kernel

private theorem moving300BernsteinCell23CertifiedRightRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell23CertifiedGain (8577/10000:ℚ) (8577/10000:ℚ) i j-(moving300BernsteinCell23CertifiedRight i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell23CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell23CertifiedRightChecked :
    check 8 (fun i j => moving300BernsteinCell23CertifiedRight i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

theorem moving300BernsteinCell23CertifiedControls (Z : Triple) (hZ : averageOffDiagonal Z=0) :
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell23CertifiedGain i r j:ℝ)) ((8417/10000:ℚ):ℚ) ((8417/10000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell23CertifiedGain i r j:ℝ)) ((8417/10000:ℚ):ℚ) ((8577/10000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell23CertifiedGain i r j:ℝ)) ((8577/10000:ℚ):ℚ) ((8577/10000:ℚ):ℚ) Z := by
  refine ⟨?_,?_,?_⟩
  · exact movingBernsteinControl_of_rational moving300BernsteinCell23CertifiedGain (8417/10000:ℚ) (8417/10000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell23CertifiedLeft moving300BernsteinCell23CertifiedLeftSymmetric moving300BernsteinCell23CertifiedLeftRounding moving300BernsteinCell23CertifiedLeftChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell23CertifiedGain (8417/10000:ℚ) (8577/10000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell23CertifiedMiddle moving300BernsteinCell23CertifiedMiddleSymmetric moving300BernsteinCell23CertifiedMiddleRounding moving300BernsteinCell23CertifiedMiddleChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell23CertifiedGain (8577/10000:ℚ) (8577/10000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell23CertifiedRight moving300BernsteinCell23CertifiedRightSymmetric moving300BernsteinCell23CertifiedRightRounding moving300BernsteinCell23CertifiedRightChecked

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell23Weight0Corner0 : MinorBoxPowers := ⟨⟨(5513098474812,5517341476495),(5513098474812,5517341476495)⟩,⟨(9542860376423,9543437303207),(9542860376423,9543437303207)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(7966340544114,7972953601541),(7966340544114,7972953601541)⟩,⟨(48125114129757,48143963098582),(48142321307741,48161181306962)⟩⟩
private theorem minor300Cell23Weight0Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1603987083/10000000000 : ℝ)≤minorWeight p (24751/30000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24751/30000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1603987083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight0Corner0.range
    (RatInterval.point (24751/30000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight0Corner1 : MinorBoxPowers := ⟨⟨(5513098474812,5517341476495),(5513098474812,5517341476495)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(8232647894986,8238493268092),(8232647894986,8238493268092)⟩,⟨(51095094723009,51115869818377),(51112873974696,51133660732681)⟩⟩
private theorem minor300Cell23Weight0Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1603987083/10000000000 : ℝ)≤minorWeight p (24751/30000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24751/30000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1603987083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight0Corner1.range
    (RatInterval.point (24751/30000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight0Corner2 : MinorBoxPowers := ⟨⟨(6599079540551,6602624342235),(6599079540551,6602624342235)⟩,⟨(9542860376423,9543437303207),(9542860376423,9543437303207)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(8489894358231,8494968385476),(8489894358231,8494968385476)⟩,⟨(51606853868309,51627965276015),(51622282679111,51643404245873)⟩⟩
private theorem minor300Cell23Weight0Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1603987083/10000000000 : ℝ)≤minorWeight p (26231/30000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (26231/30000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1603987083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight0Corner2.range
    (RatInterval.point (26231/30000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight0Corner3 : MinorBoxPowers := ⟨⟨(6599079540551,6602624342235),(6599079540551,6602624342235)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(8773703625888,8777893783663),(8773703625888,8777893783663)⟩,⟨(54660240033549,54683383916364),(54676186283975,54699340895137)⟩⟩
private theorem minor300Cell23Weight0Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1603987083/10000000000 : ℝ)≤minorWeight p (26231/30000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (26231/30000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1603987083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight0Corner3.range
    (RatInterval.point (26231/30000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight0 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1603987083/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight0Corner0Sound p hp) (minor300Cell23Weight0Corner1Sound p hp) (minor300Cell23Weight0Corner2Sound p hp) (minor300Cell23Weight0Corner3Sound p hp)

private def minor300Cell23Weight1Corner0 : MinorBoxPowers := ⟨⟨(9542860376423,9543437303207),(9542860376423,9543437303207)⟩,⟨(9542860376423,9543437303207),(9542860376423,9543437303207)⟩,⟨(6599079540551,6602624342235),(6599079540551,6602624342235)⟩,⟨(9674136641508,9675306403406),(9674136641508,9675306403406)⟩,⟨(48624690711806,48643860548642),(48639605140521,48658784576339)⟩⟩
private theorem minor300Cell23Weight1Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (944299473/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (26231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (26231/30000:ℚ))
  have h0 : (((944299473/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (26231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight1Corner1 : MinorBoxPowers := ⟨⟨(9542860376423,9543437303207),(9542860376423,9543437303207)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(6599079540551,6602624342235),(6599079540551,6602624342235)⟩,⟨(9997534026633,9997543025433),(9997534026633,9997543025433)⟩,⟨(51606853868309,51627965276015),(51622282679111,51643404245873)⟩⟩
private theorem minor300Cell23Weight1Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (944299473/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (26231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (26231/30000:ℚ))
  have h0 : (((944299473/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (26231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight1Corner2 : MinorBoxPowers := ⟨⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(9542860376423,9543437303207),(9542860376423,9543437303207)⟩,⟨(6599079540551,6602624342235),(6599079540551,6602624342235)⟩,⟨(9997534026633,9997543025433),(9997534026633,9997543025433)⟩,⟨(51606853868309,51627965276015),(51622282679111,51643404245873)⟩⟩
private theorem minor300Cell23Weight1Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (944299473/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (26231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (26231/30000:ℚ))
  have h0 : (((944299473/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (26231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight1Corner3 : MinorBoxPowers := ⟨⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(10471116768209,10471740388381),(10471116768209,10471740388381)⟩,⟨(6599079540551,6602624342235),(6599079540551,6602624342235)⟩,⟨(10330511756214,10331742285390),(10330511756214,10331742285390)⟩,⟨(54660240033549,54683383916364),(54676186283975,54699340895137)⟩⟩
private theorem minor300Cell23Weight1Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (944299473/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (26231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (26231/30000:ℚ))
  have h0 : (((944299473/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (26231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight1 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (944299473/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight1Corner0Sound p hp) (minor300Cell23Weight1Corner1Sound p hp) (minor300Cell23Weight1Corner2Sound p hp) (minor300Cell23Weight1Corner3Sound p hp)

private theorem minor300Cell23Weight2First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (5699/30000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (5699/30000 : ℝ)
  have h2 : (⟨(5699/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5699/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10961526769/10000000000000:ℚ), (58839710569/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3319/30000:ℚ) (10961526769,11058481734)) (right:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1017184150049/125000000000:ℚ), (16319146149781/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) (right:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81385693530689/10000000000000:ℚ), (40827285229737/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11109147166939/1250000000000:ℚ), (2796669038237/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(29225048577/5000000000000:ℚ), (58839710569/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) (right:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(119588898777/5000000000000:ℚ), (241007454491/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88632169881021/10000000000000:ℚ), (8925423142603/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88632169881021/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight2Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5699/30000 : ℝ)^p+(197/100 : ℝ)^p) (5699/30000 : ℝ) := by
  let v0 : ℝ := (5699/30000 : ℝ)
  have h0 : (⟨(5699/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5699/30000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(29225048577/5000000000000:ℚ), (58839710569/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) (right:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1017184150049/125000000000:ℚ), (16319146149781/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) (right:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(40716591050537/5000000000000:ℚ), (40827285229737/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22231258713593/2500000000000:ℚ), (2796669038237/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(119588898777/5000000000000:ℚ), (241007454491/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(88684027399881/10000000000000:ℚ), (8925423142603/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (88684027399881/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight2Data : MinorBoxPowers := ⟨⟨(58450097154,58839710569),(58450097154,58839710569)⟩,⟨(58450097154,58839710569),(58450097154,58839710569)⟩,⟨(81374732003920,81595730748905),(81374732003920,81595730748905)⟩,⟨(262337796114,265846805785),(262337796114,265846805785)⟩,⟨(336944347350379,337239846364767),(338483170136981,338780403420591)⟩⟩

theorem minor300Cell23Weight2 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(7889933/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight2First p hp y hy)
  have boundY : minorWeight p (5699/30000 : ℝ) y (197/100 : ℝ)≤minorWeight p (5699/30000 : ℝ) (5699/30000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (5699/30000 : ℝ) y,minorWeight_swap p (5699/30000 : ℝ) (5699/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5699/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (5699/30000:ℚ)) (RatInterval.point_contains (5699/30000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor300Cell23Weight2Data.range (RatInterval.point (5699/30000:ℚ)) (RatInterval.point (5699/30000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((7889933/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight3First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3319/30000 : ℝ)^p) (5699/30000 : ℝ) := by
  let v0 : ℝ := (3319/30000 : ℝ)
  have h0 : (⟨(3319/30000:ℚ), (3319/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3319/30000:ℚ)
  let v2 : ℝ := (5699/30000 : ℝ)
  have h2 : (⟨(5699/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5699/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1017184150049/125000000000:ℚ), (11192258865507/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) (right:=powerIntervalFromScaled (203/100:ℚ) (89284845043068,89538070924056)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10961526769/10000000000000:ℚ), (5529240867/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3319/30000:ℚ) (10961526769,11058481734)) (right:=powerIntervalFromScaled (3319/30000:ℚ) (10961526769,11058481734)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81385693530689/10000000000000:ℚ), (8954912940579/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11109147166939/1250000000000:ℚ), (49072922914373/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(29225048577/5000000000000:ℚ), (58839710569/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) (right:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(119588898777/5000000000000:ℚ), (241007454491/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88632169881021/10000000000000:ℚ), (12238333503899/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88632169881021/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight3Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5699/30000 : ℝ)^p+(3319/30000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (5699/30000 : ℝ)
  have h0 : (⟨(5699/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5699/30000:ℚ)
  let v2 : ℝ := (3319/30000 : ℝ)
  have h2 : (⟨(3319/30000:ℚ), (3319/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3319/30000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29225048577/5000000000000:ℚ), (58839710569/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) (right:=powerIntervalFromScaled (5699/30000:ℚ) (58450097154,58839710569)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(10961526769/10000000000000:ℚ), (5529240867/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3319/30000:ℚ) (10961526769,11058481734)) (right:=powerIntervalFromScaled (3319/30000:ℚ) (10961526769,11058481734)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(69411623923/10000000000000:ℚ), (69898192303/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(75797493323/10000000000000:ℚ), (15321683753/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1017184150049/125000000000:ℚ), (16319146149781/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) (right:=powerIntervalFromScaled (197/100:ℚ) (81374732003920,81595730748905)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(8324635084001/250000000000:ℚ), (66843222629503/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-20883769728387/625000000000:ℚ), (-13316351797651/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-13316351797651/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight3Data : MinorBoxPowers := ⟨⟨(58450097154,58839710569),(58450097154,58839710569)⟩,⟨(81374732003920,81595730748905),(81374732003920,81595730748905)⟩,⟨(10961526769,11058481734),(10961526769,11058481734)⟩,⟨(3405378711536,3418793284676),(3405378711536,3418793284676)⟩,⟨(336615212301053,336910340604193),(338151397439783,338448256664254)⟩⟩

theorem minor300Cell23Weight3 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3319/30000 : ℝ)^p) : minorWeight p x y z≤(50781919/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3319/30000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight3First p hp y hy)
  have boundY : minorWeight p (5699/30000 : ℝ) y (3319/30000 : ℝ)≤minorWeight p (5699/30000 : ℝ) (197/100 : ℝ) (3319/30000 : ℝ) := by
    rw [minorWeight_swap p (5699/30000 : ℝ) y,minorWeight_swap p (5699/30000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(5699/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (5699/30000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (3319/30000:ℚ))
  have exactUpper : ((minor300Cell23Weight3Data.range (RatInterval.point (5699/30000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (3319/30000:ℚ))).hi:ℝ)≤
      (((50781919/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight4Corner0 : MinorBoxPowers := ⟨⟨(13263095959574,13267942256005),(13263095959574,13267942256005)⟩,⟨(13263095959574,13267942256005),(13263095959574,13267942256005)⟩,⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(12207560263675,12216483107122),(12207560263675,12216483107122)⟩,⟨(121380958417851,121456499813346),(121486445675492,121562079038945)⟩⟩
private theorem minor300Cell23Weight4Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (904260423/10000000000 : ℝ)≤minorWeight p (32869/30000 : ℝ) (32869/30000 : ℝ) (36149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (32869/30000:ℚ))
    (RatInterval.point_contains (32869/30000:ℚ)) (RatInterval.point_contains (36149/30000:ℚ))
  have h0 : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight4Corner0.range
    (RatInterval.point (32869/30000:ℚ)) (RatInterval.point (32869/30000:ℚ))
    (RatInterval.point (36149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight4Corner1 : MinorBoxPowers := ⟨⟨(13263095959574,13267942256005),(13263095959574,13267942256005)⟩,⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(13543757668272,13558815015209),(13543757668272,13558815015209)⟩,⟨(142915648061780,143010412511895),(143069690082190,143164595111922)⟩⟩
private theorem minor300Cell23Weight4Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (904260423/10000000000 : ℝ)≤minorWeight p (32869/30000 : ℝ) (36149/30000 : ℝ) (36149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (32869/30000:ℚ))
    (RatInterval.point_contains (36149/30000:ℚ)) (RatInterval.point_contains (36149/30000:ℚ))
  have h0 : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight4Corner1.range
    (RatInterval.point (32869/30000:ℚ)) (RatInterval.point (36149/30000:ℚ))
    (RatInterval.point (36149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight4Corner2 : MinorBoxPowers := ⟨⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(13263095959574,13267942256005),(13263095959574,13267942256005)⟩,⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(13543757668272,13558815015209),(13543757668272,13558815015209)⟩,⟨(142915648061780,143010412511895),(143069690082190,143164595111922)⟩⟩
private theorem minor300Cell23Weight4Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (904260423/10000000000 : ℝ)≤minorWeight p (36149/30000 : ℝ) (32869/30000 : ℝ) (36149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36149/30000:ℚ))
    (RatInterval.point_contains (32869/30000:ℚ)) (RatInterval.point_contains (36149/30000:ℚ))
  have h0 : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight4Corner2.range
    (RatInterval.point (36149/30000:ℚ)) (RatInterval.point (32869/30000:ℚ))
    (RatInterval.point (36149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight4Corner3 : MinorBoxPowers := ⟨⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(17798147525730,17811426470866),(17798147525730,17811426470866)⟩,⟨(15026210628075,15048640677077),(15026210628075,15048640677077)⟩,⟨(165847444404252,165963569656658),(166054951358921,166171273691078)⟩⟩
private theorem minor300Cell23Weight4Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (904260423/10000000000 : ℝ)≤minorWeight p (36149/30000 : ℝ) (36149/30000 : ℝ) (36149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36149/30000:ℚ))
    (RatInterval.point_contains (36149/30000:ℚ)) (RatInterval.point_contains (36149/30000:ℚ))
  have h0 : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight4Corner3.range
    (RatInterval.point (36149/30000:ℚ)) (RatInterval.point (36149/30000:ℚ))
    (RatInterval.point (36149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight4 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (904260423/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight4Corner0Sound p hp) (minor300Cell23Weight4Corner1Sound p hp) (minor300Cell23Weight4Corner2Sound p hp) (minor300Cell23Weight4Corner3Sound p hp)

private def minor300Cell23Weight5Corner0 : MinorBoxPowers := ⟨⟨(5175539134257,5179945175683),(5175539134257,5179945175683)⟩,⟨(9100081655562,9101190448211),(9100081655562,9101190448211)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(7660209083573,7667664521946),(7660209083573,7667664521946)⟩,⟨(47198121439001,47216378455742),(47219481415072,47237752020941)⟩⟩
private theorem minor300Cell23Weight5Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1533972989/10000000000 : ℝ)≤minorWeight p (24251/30000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24251/30000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1533972989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight5Corner0.range
    (RatInterval.point (24251/30000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight5Corner1 : MinorBoxPowers := ⟨⟨(5175539134257,5179945175683),(5175539134257,5179945175683)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(8181037837328,8187034467791),(8181037837328,8187034467791)⟩,⟨(53165510723894,53187654178457),(53188536576530,53210695363653)⟩⟩
private theorem minor300Cell23Weight5Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1533972989/10000000000 : ℝ)≤minorWeight p (24251/30000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24251/30000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1533972989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight5Corner1.range
    (RatInterval.point (24251/30000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight5Corner2 : MinorBoxPowers := ⟨⟨(6996352343577,6999581861703),(6996352343577,6999581861703)⟩,⟨(9100081655562,9101190448211),(9100081655562,9101190448211)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(8522864644294,8527837742333),(8522864644294,8527837742333)⟩,⟨(53046676749889,53068741114305),(53065199271404,53087275959152)⟩⟩
private theorem minor300Cell23Weight5Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1533972989/10000000000 : ℝ)≤minorWeight p (26731/30000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (26731/30000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1533972989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight5Corner2.range
    (RatInterval.point (26731/30000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight5Corner3 : MinorBoxPowers := ⟨⟨(6996352343577,6999581861703),(6996352343577,6999581861703)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(9102346603947,9105471598605),(9102346603947,9105471598605)⟩,⟨(59292038873643,59318346393792),(59312054598040,59338375990549)⟩⟩
private theorem minor300Cell23Weight5Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1533972989/10000000000 : ℝ)≤minorWeight p (26731/30000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (26731/30000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1533972989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight5Corner3.range
    (RatInterval.point (26731/30000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight5 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1533972989/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight5Corner0Sound p hp) (minor300Cell23Weight5Corner1Sound p hp) (minor300Cell23Weight5Corner2Sound p hp) (minor300Cell23Weight5Corner3Sound p hp)

private def minor300Cell23Weight6Corner0 : MinorBoxPowers := ⟨⟨(9100081655562,9101190448211),(9100081655562,9101190448211)⟩,⟨(9100081655562,9101190448211),(9100081655562,9101190448211)⟩,⟨(6996352343577,6999581861703),(6996352343577,6999581861703)⟩,⟨(9354135174543,9356414808631),(9354135174543,9356414808631)⟩,⟨(47084865611823,47103050615985),(47101932869131,47120128720993)⟩⟩
private theorem minor300Cell23Weight6Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (224704027/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (26731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (26731/30000:ℚ))
  have h0 : (((224704027/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (26731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight6Corner1 : MinorBoxPowers := ⟨⟨(9100081655562,9101190448211),(9100081655562,9101190448211)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(6996352343577,6999581861703),(6996352343577,6999581861703)⟩,⟨(9990136426239,9990172406992),(9990136426239,9990172406992)⟩,⟨(53046676749889,53068741114305),(53065199271404,53087275959152)⟩⟩
private theorem minor300Cell23Weight6Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (224704027/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (26731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (26731/30000:ℚ))
  have h0 : (((224704027/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (26731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight6Corner2 : MinorBoxPowers := ⟨⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(9100081655562,9101190448211),(9100081655562,9101190448211)⟩,⟨(6996352343577,6999581861703),(6996352343577,6999581861703)⟩,⟨(9990136426239,9990172406992),(9990136426239,9990172406992)⟩,⟨(53046676749889,53068741114305),(53065199271404,53087275959152)⟩⟩
private theorem minor300Cell23Weight6Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (224704027/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (26731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (26731/30000:ℚ))
  have h0 : (((224704027/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (26731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight6Corner3 : MinorBoxPowers := ⟨⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(10957026166459,10958321749331),(10957026166459,10958321749331)⟩,⟨(6996352343577,6999581861703),(6996352343577,6999581861703)⟩,⟨(10666857633260,10669380327805),(10666857633260,10669380327805)⟩,⟨(59292038873643,59318346393792),(59312054598040,59338375990549)⟩⟩
private theorem minor300Cell23Weight6Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (224704027/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (26731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (26731/30000:ℚ))
  have h0 : (((224704027/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (26731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight6 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (224704027/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight6Corner0Sound p hp) (minor300Cell23Weight6Corner1Sound p hp) (minor300Cell23Weight6Corner2Sound p hp) (minor300Cell23Weight6Corner3Sound p hp)

private theorem minor300Cell23Weight7First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (6649/30000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (6649/30000 : ℝ)
  have h2 : (⟨(6649/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6649/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1929549959/5000000000000:ℚ), (23694288417/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2369/30000:ℚ) (3859099918,3898488418)) (right:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1552075861369/200000000000:ℚ), (38904887175903/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) (right:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4850478260523/625000000000:ℚ), (38952275752737/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84747556167857/10000000000000:ℚ), (1707667769/200000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(23551914219/2500000000000:ℚ), (23694288417/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) (right:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(12046804123/312500000000:ℚ), (15528288857/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(164764353411/19531250000:ℚ), (5312368169879/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (164764353411/19531250000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight7Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6649/30000 : ℝ)^p+(97/50 : ℝ)^p) (6649/30000 : ℝ) := by
  let v0 : ℝ := (6649/30000 : ℝ)
  have h0 : (⟨(6649/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6649/30000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(23551914219/2500000000000:ℚ), (23694288417/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) (right:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1552075861369/200000000000:ℚ), (38904887175903/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) (right:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38849000362663/5000000000000:ℚ), (38952275752737/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16969243358411/2000000000000:ℚ), (1707667769/200000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(12046804123/312500000000:ℚ), (15528288857/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8445800957063/1000000000000:ℚ), (5312368169879/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8445800957063/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight7Data : MinorBoxPowers := ⟨⟨(94207656876,94777153668),(94207656876,94777153668)⟩,⟨(94207656876,94777153668),(94207656876,94777153668)⟩,⟨(77603793068450,77809774351806),(77603793068450,77809774351806)⟩,⟨(367817248674,372277690367),(367817248674,372277690367)⟩,⟨(311695021619396,311962320916745),(313087642076853,313356483789735)⟩⟩

theorem minor300Cell23Weight7 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(11943653/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight7First p hp y hy)
  have boundY : minorWeight p (6649/30000 : ℝ) y (97/50 : ℝ)≤minorWeight p (6649/30000 : ℝ) (6649/30000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (6649/30000 : ℝ) y,minorWeight_swap p (6649/30000 : ℝ) (6649/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6649/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (6649/30000:ℚ)) (RatInterval.point_contains (6649/30000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor300Cell23Weight7Data.range (RatInterval.point (6649/30000:ℚ)) (RatInterval.point (6649/30000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((11943653/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight8First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2369/30000 : ℝ)^p) (6649/30000 : ℝ) := by
  let v0 : ℝ := (2369/30000 : ℝ)
  have h0 : (⟨(2369/30000:ℚ), (2369/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2369/30000:ℚ)
  let v2 : ℝ := (6649/30000 : ℝ)
  have h2 : (⟨(6649/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6649/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1552075861369/200000000000:ℚ), (93698559514413/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) (right:=powerIntervalFromScaled (103/50:ℚ) (93428084612266,93698559514413)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1929549959/5000000000000:ℚ), (1949244209/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2369/30000:ℚ) (3859099918,3898488418)) (right:=powerIntervalFromScaled (2369/30000:ℚ) (3859099918,3898488418)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4850478260523/625000000000:ℚ), (93702458002831/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84747556167857/10000000000000:ℚ), (102697893971103/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(23551914219/2500000000000:ℚ), (23694288417/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) (right:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(12046804123/312500000000:ℚ), (15528288857/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(164764353411/19531250000:ℚ), (102312396239167/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (164764353411/19531250000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight8Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6649/30000 : ℝ)^p+(2369/30000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (6649/30000 : ℝ)
  have h0 : (⟨(6649/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6649/30000:ℚ)
  let v2 : ℝ := (2369/30000 : ℝ)
  have h2 : (⟨(2369/30000:ℚ), (2369/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2369/30000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(23551914219/2500000000000:ℚ), (23694288417/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) (right:=powerIntervalFromScaled (6649/30000:ℚ) (94207656876,94777153668)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1929549959/5000000000000:ℚ), (1949244209/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2369/30000:ℚ) (3859099918,3898488418)) (right:=powerIntervalFromScaled (2369/30000:ℚ) (3859099918,3898488418)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(49033378397/5000000000000:ℚ), (49337821043/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(107088898419/10000000000000:ℚ), (108148503727/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1552075861369/200000000000:ℚ), (38904887175903/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) (right:=powerIntervalFromScaled (97/50:ℚ) (77603793068450,77809774351806)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(317554721236097/10000000000000:ℚ), (159354417872499/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-318601746846579/10000000000000:ℚ), (-31744657273237/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-31744657273237/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight8Data : MinorBoxPowers := ⟨⟨(94207656876,94777153668),(94207656876,94777153668)⟩,⟨(77603793068450,77809774351806),(77603793068450,77809774351806)⟩,⟨(3859099918,3898488418),(3859099918,3898488418)⟩,⟨(3965032411582,3978441665294),(3965032411582,3978441665294)⟩,⟨(311088327471277,311354955301422),(312476290163883,312744454575004)⟩⟩

theorem minor300Cell23Weight8 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2369/30000 : ℝ)^p) : minorWeight p x y z≤(15985981/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2369/30000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight8First p hp y hy)
  have boundY : minorWeight p (6649/30000 : ℝ) y (2369/30000 : ℝ)≤minorWeight p (6649/30000 : ℝ) (97/50 : ℝ) (2369/30000 : ℝ) := by
    rw [minorWeight_swap p (6649/30000 : ℝ) y,minorWeight_swap p (6649/30000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(6649/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (6649/30000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (2369/30000:ℚ))
  have exactUpper : ((minor300Cell23Weight8Data.range (RatInterval.point (6649/30000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (2369/30000:ℚ))).hi:ℝ)≤
      (((15985981/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight9Corner0 : MinorBoxPowers := ⟨⟨(11592981381534,11595198429030),(11592981381534,11595198429030)⟩,⟨(11592981381534,11595198429030),(11592981381534,11595198429030)⟩,⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(11100525171022,11104771316851),(11100525171022,11104771316851)⟩,⟨(116276645097673,116347764058653),(116377800260764,116449006328794)⟩⟩
private theorem minor300Cell23Weight9Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (201648619/2500000000 : ℝ)≤minorWeight p (31469/30000 : ℝ) (31469/30000 : ℝ) (37549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31469/30000:ℚ))
    (RatInterval.point_contains (31469/30000:ℚ)) (RatInterval.point_contains (37549/30000:ℚ))
  have h0 : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight9Corner0.range
    (RatInterval.point (31469/30000:ℚ)) (RatInterval.point (31469/30000:ℚ))
    (RatInterval.point (37549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight9Corner1 : MinorBoxPowers := ⟨⟨(11592981381534,11595198429030),(11592981381534,11595198429030)⟩,⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(13462222952469,13476891563831),(13462222952469,13476891563831)⟩,⟨(156746768546984,156854315312115),(156941144270077,157048872906724)⟩⟩
private theorem minor300Cell23Weight9Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (201648619/2500000000 : ℝ)≤minorWeight p (31469/30000 : ℝ) (37549/30000 : ℝ) (37549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31469/30000:ℚ))
    (RatInterval.point_contains (37549/30000:ℚ)) (RatInterval.point_contains (37549/30000:ℚ))
  have h0 : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight9Corner1.range
    (RatInterval.point (31469/30000:ℚ)) (RatInterval.point (37549/30000:ℚ))
    (RatInterval.point (37549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight9Corner2 : MinorBoxPowers := ⟨⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(11592981381534,11595198429030),(11592981381534,11595198429030)⟩,⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(13462222952469,13476891563831),(13462222952469,13476891563831)⟩,⟨(156746768546984,156854315312115),(156941144270077,157048872906724)⟩⟩
private theorem minor300Cell23Weight9Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (201648619/2500000000 : ℝ)≤minorWeight p (37549/30000 : ℝ) (31469/30000 : ℝ) (37549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (37549/30000:ℚ))
    (RatInterval.point_contains (31469/30000:ℚ)) (RatInterval.point_contains (37549/30000:ℚ))
  have h0 : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight9Corner2.range
    (RatInterval.point (37549/30000:ℚ)) (RatInterval.point (31469/30000:ℚ))
    (RatInterval.point (37549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight9Corner3 : MinorBoxPowers := ⟨⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(20017012353963,20034991646491),(20017012353963,20034991646491)⟩,⟨(16326384925922,16355726834972),(16326384925922,16355726834972)⟩,⟨(201955463219150,202106792709895),(202259682254207,202411315636059)⟩⟩
private theorem minor300Cell23Weight9Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (201648619/2500000000 : ℝ)≤minorWeight p (37549/30000 : ℝ) (37549/30000 : ℝ) (37549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (37549/30000:ℚ))
    (RatInterval.point_contains (37549/30000:ℚ)) (RatInterval.point_contains (37549/30000:ℚ))
  have h0 : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight9Corner3.range
    (RatInterval.point (37549/30000:ℚ)) (RatInterval.point (37549/30000:ℚ))
    (RatInterval.point (37549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight9 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (201648619/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight9Corner0Sound p hp) (minor300Cell23Weight9Corner1Sound p hp) (minor300Cell23Weight9Corner2Sound p hp) (minor300Cell23Weight9Corner3Sound p hp)

private def minor300Cell23Weight10Corner0 : MinorBoxPowers := ⟨⟨(4852256569890,4856792107901),(4852256569890,4856792107901)⟩,⟨(8671424325754,8673021538950),(8671424325754,8673021538950)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(7360480426119,7368717484257),(7360480426119,7368717484257)⟩,⟨(46413619768028,46431379367361),(46439010291113,46456785937959)⟩⟩
private theorem minor300Cell23Weight10Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1464598949/10000000000 : ℝ)≤minorWeight p (7917/10000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7917/10000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1464598949/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight10Corner0.range
    (RatInterval.point (7917/10000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight10Corner1 : MinorBoxPowers := ⟨⟨(4852256569890,4856792107901),(4852256569890,4856792107901)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(8124074945826,8130237145793),(8124074945826,8130237145793)⟩,⟨(55417267495748,55440921966722),(55445947677729,55469621543396)⟩⟩
private theorem minor300Cell23Weight10Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1464598949/10000000000 : ℝ)≤minorWeight p (7917/10000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7917/10000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1464598949/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight10Corner1.range
    (RatInterval.point (7917/10000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight10Corner2 : MinorBoxPowers := ⟨⟨(7409509693543,7412380437253),(7409509693543,7412380437253)⟩,⟨(8671424325754,8673021538950),(8671424325754,8673021538950)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(8550440612167,8555328937721),(8550440612167,8555328937721)⟩,⟨(54652214513512,54675352997342),(54673795209040,54696948211456)⟩⟩
private theorem minor300Cell23Weight10Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1464598949/10000000000 : ℝ)≤minorWeight p (9077/10000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9077/10000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1464598949/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight10Corner2.range
    (RatInterval.point (9077/10000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight10Corner3 : MinorBoxPowers := ⟨⟨(7409509693543,7412380437253),(7409509693543,7412380437253)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(9437484556929,9439478887954),(9437484556929,9439478887954)⟩,⟨(64237782358468,64267567502378),(64262310212203,64292112845938)⟩⟩
private theorem minor300Cell23Weight10Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1464598949/10000000000 : ℝ)≤minorWeight p (9077/10000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9077/10000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1464598949/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight10Corner3.range
    (RatInterval.point (9077/10000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight10 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1464598949/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight10Corner0Sound p hp) (minor300Cell23Weight10Corner1Sound p hp) (minor300Cell23Weight10Corner2Sound p hp) (minor300Cell23Weight10Corner3Sound p hp)

private def minor300Cell23Weight11Corner0 : MinorBoxPowers := ⟨⟨(8671424325754,8673021538950),(8671424325754,8673021538950)⟩,⟨(8671424325754,8673021538950),(8671424325754,8673021538950)⟩,⟨(7409509693543,7412380437253),(7409509693543,7412380437253)⟩,⟨(9039978352794,9043308855816),(9039978352794,9043308855816)⟩,⟨(45701615874730,45718926885441),(45720392583166,45737715388568)⟩⟩
private theorem minor300Cell23Weight11Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (856174491/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (9077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (9077/10000:ℚ))
  have h0 : (((856174491/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (9077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight11Corner1 : MinorBoxPowers := ⟨⟨(8671424325754,8673021538950),(8671424325754,8673021538950)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(7409509693543,7412380437253),(7409509693543,7412380437253)⟩,⟨(9977808158573,9977889061091),(9977808158573,9977889061091)⟩,⟨(54652214513512,54675352997342),(54673795209040,54696948211456)⟩⟩
private theorem minor300Cell23Weight11Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (856174491/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (9077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (9077/10000:ℚ))
  have h0 : (((856174491/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (9077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight11Corner2 : MinorBoxPowers := ⟨⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(8671424325754,8673021538950),(8671424325754,8673021538950)⟩,⟨(7409509693543,7412380437253),(7409509693543,7412380437253)⟩,⟨(9977808158573,9977889061091),(9977808158573,9977889061091)⟩,⟨(54652214513512,54675352997342),(54673795209040,54696948211456)⟩⟩
private theorem minor300Cell23Weight11Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (856174491/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (9077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (9077/10000:ℚ))
  have h0 : (((856174491/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (9077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight11Corner3 : MinorBoxPowers := ⟨⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(11457967077961,11459984631668),(11457967077961,11459984631668)⟩,⟨(7409509693543,7412380437253),(7409509693543,7412380437253)⟩,⟨(11009053401000,11012930757576),(11009053401000,11012930757576)⟩,⟨(64237782358468,64267567502378),(64262310212203,64292112845938)⟩⟩
private theorem minor300Cell23Weight11Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (856174491/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (9077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (9077/10000:ℚ))
  have h0 : (((856174491/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (9077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight11 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (856174491/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight11Corner0Sound p hp) (minor300Cell23Weight11Corner1Sound p hp) (minor300Cell23Weight11Corner2Sound p hp) (minor300Cell23Weight11Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell23Weight12First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (2533/10000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (2533/10000 : ℝ)
  have h2 : (⟨(2533/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2533/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(197383161/2500000000000:ℚ), (8951998983/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (473/10000:ℚ) (789532644,799227922)) (right:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1848822339827/250000000000:ℚ), (14828912434721/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) (right:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18488420781431/2500000000000:ℚ), (74287794157333/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8075742197329/1000000000000:ℚ), (81419422396437/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(71223703417/5000000000000:ℚ), (8951998983/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) (right:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(145723697191/2500000000000:ℚ), (11733564107/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4008537188397/500000000000:ℚ), (80836527607673/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4008537188397/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight12Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2533/10000 : ℝ)^p+(191/100 : ℝ)^p) (2533/10000 : ℝ) := by
  let v0 : ℝ := (2533/10000 : ℝ)
  have h0 : (⟨(2533/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2533/10000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(71223703417/5000000000000:ℚ), (8951998983/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) (right:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1848822339827/250000000000:ℚ), (14828912434721/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) (right:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37047670499957/5000000000000:ℚ), (74287794157333/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40456056185953/5000000000000:ℚ), (81419422396437/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(145723697191/2500000000000:ℚ), (11733564107/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(20081358541639/2500000000000:ℚ), (80836527607673/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (20081358541639/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight12Data : MinorBoxPowers := ⟨⟨(142447406834,143231983728),(142447406834,143231983728)⟩,⟨(142447406834,143231983728),(142447406834,143231983728)⟩,⟨(73952893593080,74144562173605),(73952893593080,74144562173605)⟩,⟨(492910802364,498355498711),(492910802364,498355498711)⟩,⟨(288188487331848,288429991663314),(289447271272078,289690145144877)⟩⟩

theorem minor300Cell23Weight12 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(17292693/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight12First p hp y hy)
  have boundY : minorWeight p (2533/10000 : ℝ) y (191/100 : ℝ)≤minorWeight p (2533/10000 : ℝ) (2533/10000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (2533/10000 : ℝ) y,minorWeight_swap p (2533/10000 : ℝ) (2533/10000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2533/10000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (2533/10000:ℚ)) (RatInterval.point_contains (2533/10000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor300Cell23Weight12Data.range (RatInterval.point (2533/10000:ℚ)) (RatInterval.point (2533/10000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((17292693/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight13First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(473/10000 : ℝ)^p) (2533/10000 : ℝ) := by
  let v0 : ℝ := (473/10000 : ℝ)
  have h0 : (⟨(473/10000:ℚ), (473/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (473/10000:ℚ)
  let v2 : ℝ := (2533/10000 : ℝ)
  have h2 : (⟨(2533/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2533/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1848822339827/250000000000:ℚ), (24497000467023/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) (right:=powerIntervalFromScaled (209/100:ℚ) (97699494496165,97988001868092)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(197383161/2500000000000:ℚ), (399613961/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (473/10000:ℚ) (789532644,799227922)) (right:=powerIntervalFromScaled (473/10000:ℚ) (789532644,799227922)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18488420781431/2500000000000:ℚ), (48994400548007/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8075742197329/1000000000000:ℚ), (6712232875077/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(71223703417/5000000000000:ℚ), (8951998983/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) (right:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(145723697191/2500000000000:ℚ), (11733564107/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4008537188397/500000000000:ℚ), (26703207803117/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4008537188397/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight13Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2533/10000 : ℝ)^p+(473/10000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (2533/10000 : ℝ)
  have h0 : (⟨(2533/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2533/10000:ℚ)
  let v2 : ℝ := (473/10000 : ℝ)
  have h2 : (⟨(473/10000:ℚ), (473/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (473/10000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(71223703417/5000000000000:ℚ), (8951998983/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) (right:=powerIntervalFromScaled (2533/10000:ℚ) (142447406834,143231983728)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(197383161/2500000000000:ℚ), (399613961/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (473/10000:ℚ) (789532644,799227922)) (right:=powerIntervalFromScaled (473/10000:ℚ) (789532644,799227922)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(71618469739/5000000000000:ℚ), (2880624233/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(156414737909/10000000000000:ℚ), (157858207969/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1848822339827/250000000000:ℚ), (14828912434721/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) (right:=powerIntervalFromScaled (191/100:ℚ) (73952893593080,74144562173605)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(302615240582883/10000000000000:ℚ), (303696126663087/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-151769855962589/5000000000000:ℚ), (-151228691187457/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-151228691187457/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight13Data : MinorBoxPowers := ⟨⟨(142447406834,143231983728),(142447406834,143231983728)⟩,⟨(73952893593080,74144562173605),(73952893593080,74144562173605)⟩,⟨(789532644,799227922),(789532644,799227922)⟩,⟨(4512287246718,4525411376377),(4512287246718,4525411376377)⟩,⟨(287267110395475,287507613149444),(288519225187933,288761089225467)⟩⟩

theorem minor300Cell23Weight13 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(473/10000 : ℝ)^p) : minorWeight p x y z≤(19691653/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(473/10000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight13First p hp y hy)
  have boundY : minorWeight p (2533/10000 : ℝ) y (473/10000 : ℝ)≤minorWeight p (2533/10000 : ℝ) (191/100 : ℝ) (473/10000 : ℝ) := by
    rw [minorWeight_swap p (2533/10000 : ℝ) y,minorWeight_swap p (2533/10000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(2533/10000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (2533/10000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (473/10000:ℚ))
  have exactUpper : ((minor300Cell23Weight13Data.range (RatInterval.point (2533/10000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (473/10000:ℚ))).hi:ℝ)≤
      (((19691653/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight14Corner0 : MinorBoxPowers := ⟨⟨(10071287234116,10071379783996),(10071287234116,10071379783996)⟩,⟨(10071287234116,10071379783996),(10071287234116,10071379783996)⟩,⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(10050300405534,10050485120423),(10050300405534,10050485120423)⟩,⟨(113383006374131,113451642926376),(113488460565556,113557187264742)⟩⟩
private theorem minor300Cell23Weight14Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (72249401/1000000000 : ℝ)≤minorWeight p (10023/10000 : ℝ) (10023/10000 : ℝ) (12983/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (10023/10000:ℚ))
    (RatInterval.point_contains (10023/10000:ℚ)) (RatInterval.point_contains (12983/10000:ℚ))
  have h0 : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight14Corner0.range
    (RatInterval.point (10023/10000:ℚ)) (RatInterval.point (10023/10000:ℚ))
    (RatInterval.point (12983/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight14Corner1 : MinorBoxPowers := ⟨⟨(10071287234116,10071379783996),(10071287234116,10071379783996)⟩,⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(13331993212961,13346044698325),(13331993212961,13346044698325)⟩,⟨(173778465287775,173902168361507),(174027588155605,174151530742553)⟩⟩
private theorem minor300Cell23Weight14Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (72249401/1000000000 : ℝ)≤minorWeight p (10023/10000 : ℝ) (12983/10000 : ℝ) (12983/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (10023/10000:ℚ))
    (RatInterval.point_contains (12983/10000:ℚ)) (RatInterval.point_contains (12983/10000:ℚ))
  have h0 : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight14Corner1.range
    (RatInterval.point (10023/10000:ℚ)) (RatInterval.point (12983/10000:ℚ))
    (RatInterval.point (12983/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight14Corner2 : MinorBoxPowers := ⟨⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(10071287234116,10071379783996),(10071287234116,10071379783996)⟩,⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(13331993212961,13346044698325),(13331993212961,13346044698325)⟩,⟨(173778465287775,173902168361507),(174027588155605,174151530742553)⟩⟩
private theorem minor300Cell23Weight14Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (72249401/1000000000 : ℝ)≤minorWeight p (12983/10000 : ℝ) (10023/10000 : ℝ) (12983/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (12983/10000:ℚ))
    (RatInterval.point_contains (10023/10000:ℚ)) (RatInterval.point_contains (12983/10000:ℚ))
  have h0 : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight14Corner2.range
    (RatInterval.point (12983/10000:ℚ)) (RatInterval.point (10023/10000:ℚ))
    (RatInterval.point (12983/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight14Corner3 : MinorBoxPowers := ⟨⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(22415873987888,22439293381466),(22415873987888,22439293381466)⟩,⟨(17685246794470,17722220067543),(17685246794470,17722220067543)⟩,⟨(244157746725368,244352255651188),(244585574953567,244780531514392)⟩⟩
private theorem minor300Cell23Weight14Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (72249401/1000000000 : ℝ)≤minorWeight p (12983/10000 : ℝ) (12983/10000 : ℝ) (12983/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (12983/10000:ℚ))
    (RatInterval.point_contains (12983/10000:ℚ)) (RatInterval.point_contains (12983/10000:ℚ))
  have h0 : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight14Corner3.range
    (RatInterval.point (12983/10000:ℚ)) (RatInterval.point (12983/10000:ℚ))
    (RatInterval.point (12983/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight14 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (72249401/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight14Corner0Sound p hp) (minor300Cell23Weight14Corner1Sound p hp) (minor300Cell23Weight14Corner2Sound p hp) (minor300Cell23Weight14Corner3Sound p hp)

private def minor300Cell23Weight15Corner0 : MinorBoxPowers := ⟨⟨(4542928492800,4547561901534),(4542928492800,4547561901534)⟩,⟨(8256649230665,8258693017596),(8256649230665,8258693017596)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(7067133016242,7076092030869),(7067133016242,7076092030869)⟩,⟨(45767874490579,45785227130574),(45797205539809,45814576615697)⟩⟩
private theorem minor300Cell23Weight15Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (34798137/250000000 : ℝ)≤minorWeight p (23251/30000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (23251/30000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((34798137/250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight15Corner0.range
    (RatInterval.point (23251/30000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight15Corner1 : MinorBoxPowers := ⟨⟨(4542928492800,4547561901534),(4542928492800,4547561901534)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(8061769307404,8068110941498),(8061769307404,8068110941498)⟩,⟨(57857982146029,57883300180919),(57892768058831,57918109991633)⟩⟩
private theorem minor300Cell23Weight15Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (34798137/250000000 : ℝ)≤minorWeight p (23251/30000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (23251/30000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((34798137/250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight15Corner1.range
    (RatInterval.point (23251/30000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight15Corner2 : MinorBoxPowers := ⟨⟨(7838877521208,7841343909026),(7838877521208,7841343909026)⟩,⟨(8256649230665,8258693017596),(8256649230665,8258693017596)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(8572617652221,8577437567564),(8572617652221,8577437567564)⟩,⟨(56429830543154,56454171977833),(56454442158348,56478800347283)⟩⟩
private theorem minor300Cell23Weight15Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (34798137/250000000 : ℝ)≤minorWeight p (27731/30000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (27731/30000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((34798137/250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight15Corner2.range
    (RatInterval.point (27731/30000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight15Corner3 : MinorBoxPowers := ⟨⟨(7838877521208,7841343909026),(7838877521208,7841343909026)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(9779137553227,9779934685274),(9779137553227,9779934685274)⟩,⟨(69513522534013,69547121955620),(69543035394142,69576656441317)⟩⟩
private theorem minor300Cell23Weight15Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (34798137/250000000 : ℝ)≤minorWeight p (27731/30000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (27731/30000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((34798137/250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight15Corner3.range
    (RatInterval.point (27731/30000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight15 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (34798137/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight15Corner0Sound p hp) (minor300Cell23Weight15Corner1Sound p hp) (minor300Cell23Weight15Corner2Sound p hp) (minor300Cell23Weight15Corner3Sound p hp)

private def minor300Cell23Weight16Corner0 : MinorBoxPowers := ⟨⟨(8256649230665,8258693017596),(8256649230665,8258693017596)⟩,⟨(8256649230665,8258693017596),(8256649230665,8258693017596)⟩,⟨(7838877521208,7841343909026),(7838877521208,7841343909026)⟩,⟨(8731648713084,8735971977328),(8731648713084,8735971977328)⟩,⟨(44469611011978,44486152374278),(44489678568738,44506232399922)⟩⟩
private theorem minor300Cell23Weight16Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1632316817/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (27731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (27731/30000:ℚ))
  have h0 : (((1632316817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (27731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight16Corner1 : MinorBoxPowers := ⟨⟨(8256649230665,8258693017596),(8256649230665,8258693017596)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(7838877521208,7841343909026),(7838877521208,7841343909026)⟩,⟨(9960550825404,9960694517174),(9960550825404,9960694517174)⟩,⟨(56429830543154,56454171977833),(56454442158348,56478800347283)⟩⟩
private theorem minor300Cell23Weight16Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1632316817/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (27731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (27731/30000:ℚ))
  have h0 : (((1632316817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (27731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight16Corner2 : MinorBoxPowers := ⟨⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(8256649230665,8258693017596),(8256649230665,8258693017596)⟩,⟨(7838877521208,7841343909026),(7838877521208,7841343909026)⟩,⟨(9960550825404,9960694517174),(9960550825404,9960694517174)⟩,⟨(56429830543154,56454171977833),(56454442158348,56478800347283)⟩⟩
private theorem minor300Cell23Weight16Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1632316817/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (27731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (27731/30000:ℚ))
  have h0 : (((1632316817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (27731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight16Corner3 : MinorBoxPowers := ⟨⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(11974178706220,11976969920768),(11974178706220,11976969920768)⟩,⟨(7838877521208,7841343909026),(7838877521208,7841343909026)⟩,⟨(11357114642988,11362410010474),(11357114642988,11362410010474)⟩,⟨(69513522534013,69547121955620),(69543035394142,69576656441317)⟩⟩
private theorem minor300Cell23Weight16Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1632316817/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (27731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (27731/30000:ℚ))
  have h0 : (((1632316817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (27731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight16 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1632316817/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight16Corner0Sound p hp) (minor300Cell23Weight16Corner1Sound p hp) (minor300Cell23Weight16Corner2Sound p hp) (minor300Cell23Weight16Corner3Sound p hp)

private theorem minor300Cell23Weight17First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (8549/30000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (8549/30000 : ℝ)
  have h2 : (⟨(8549/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8549/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(25632071/10000000000000:ℚ), (5154223533/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (469/30000:ℚ) (25632071,26061988)) (right:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(70420007975921/10000000000000:ℚ), (17649512330129/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) (right:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8802504200999/1250000000000:ℚ), (17701054565459/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76898676699927/10000000000000:ℚ), (77601423214973/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(102568126169/5000000000000:ℚ), (5154223533/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) (right:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(839417544567/10000000000000:ℚ), (844467983647/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1901355217907/250000000000:ℚ), (38381002835203/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1901355217907/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight17Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((8549/30000 : ℝ)^p+(47/25 : ℝ)^p) (8549/30000 : ℝ) := by
  let v0 : ℝ := (8549/30000 : ℝ)
  have h0 : (⟨(8549/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8549/30000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(102568126169/5000000000000:ℚ), (5154223533/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) (right:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(70420007975921/10000000000000:ℚ), (17649512330129/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) (right:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70625144228259/10000000000000:ℚ), (17701054565459/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38561328748629/5000000000000:ℚ), (77601423214973/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(839417544567/10000000000000:ℚ), (844467983647/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(76278189513611/10000000000000:ℚ), (38381002835203/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (76278189513611/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight17Data : MinorBoxPowers := ⟨⟨(205136252338,206168941320),(205136252338,206168941320)⟩,⟨(205136252338,206168941320),(205136252338,206168941320)⟩,⟨(70420007975921,70598049320516),(70420007975921,70598049320516)⟩,⟨(638129151280,644570213381),(638129151280,644570213381)⟩,⟨(266357010695429,266574986256940),(267493522424447,267712712144760)⟩⟩

theorem minor300Cell23Weight17 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(6049871/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight17First p hp y hy)
  have boundY : minorWeight p (8549/30000 : ℝ) y (47/25 : ℝ)≤minorWeight p (8549/30000 : ℝ) (8549/30000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (8549/30000 : ℝ) y,minorWeight_swap p (8549/30000 : ℝ) (8549/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(8549/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (8549/30000:ℚ)) (RatInterval.point_contains (8549/30000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor300Cell23Weight17Data.range (RatInterval.point (8549/30000:ℚ)) (RatInterval.point (8549/30000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((6049871/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight18First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(469/30000 : ℝ)^p) (8549/30000 : ℝ) := by
  let v0 : ℝ := (469/30000 : ℝ)
  have h0 : (⟨(469/30000:ℚ), (469/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (469/30000:ℚ)
  let v2 : ℝ := (8549/30000 : ℝ)
  have h2 : (⟨(8549/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8549/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(70420007975921/10000000000000:ℚ), (20481691532591/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) (right:=powerIntervalFromScaled (53/25:ℚ) (102101114328962,102408457662955)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25632071/10000000000000:ℚ), (6515497/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (469/30000:ℚ) (25632071,26061988)) (right:=powerIntervalFromScaled (469/30000:ℚ) (25632071,26061988)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8802504200999/1250000000000:ℚ), (102408483724943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76898676699927/10000000000000:ℚ), (56119849081269/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(102568126169/5000000000000:ℚ), (5154223533/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) (right:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(839417544567/10000000000000:ℚ), (844467983647/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1901355217907/250000000000:ℚ), (111400280617971/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1901355217907/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight18Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((8549/30000 : ℝ)^p+(469/30000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (8549/30000 : ℝ)
  have h0 : (⟨(8549/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8549/30000:ℚ)
  let v2 : ℝ := (469/30000 : ℝ)
  have h2 : (⟨(469/30000:ℚ), (469/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (469/30000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(102568126169/5000000000000:ℚ), (5154223533/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) (right:=powerIntervalFromScaled (8549/30000:ℚ) (205136252338,206168941320)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(25632071/10000000000000:ℚ), (6515497/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (469/30000:ℚ) (25632071,26061988)) (right:=powerIntervalFromScaled (469/30000:ℚ) (25632071,26061988)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(205161884409/10000000000000:ℚ), (51548750827/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(112018388887/5000000000000:ℚ), (112994861813/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(70420007975921/10000000000000:ℚ), (17649512330129/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) (right:=powerIntervalFromScaled (47/25:ℚ) (70420007975921,70598049320516)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(72039668159367/2500000000000:ℚ), (144584805008417/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-14447278661953/500000000000:ℚ), (-143966341456921/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-143966341456921/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight18Data : MinorBoxPowers := ⟨⟨(205136252338,206168941320),(205136252338,206168941320)⟩,⟨(70420007975921,70598049320516),(70420007975921,70598049320516)⟩,⟨(25632071,26061988),(25632071,26061988)⟩,⟨(5045814670747,5058427006771),(5045814670747,5058427006771)⟩,⟨(265065098382632,265281695237334),(266192878588072,266410678903743)⟩⟩

theorem minor300Cell23Weight18 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(469/30000 : ℝ)^p) : minorWeight p x y z≤(190837159/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(469/30000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight18First p hp y hy)
  have boundY : minorWeight p (8549/30000 : ℝ) y (469/30000 : ℝ)≤minorWeight p (8549/30000 : ℝ) (47/25 : ℝ) (469/30000 : ℝ) := by
    rw [minorWeight_swap p (8549/30000 : ℝ) y,minorWeight_swap p (8549/30000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(8549/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (8549/30000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (469/30000:ℚ))
  have exactUpper : ((minor300Cell23Weight18Data.range (RatInterval.point (8549/30000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (469/30000:ℚ))).hi:ℝ)≤
      (((190837159/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight19Corner0 : MinorBoxPowers := ⟨⟨(8689240816712,8690818265009),(8689240816712,8690818265009)⟩,⟨(8689240816712,8690818265009),(8689240816712,8690818265009)⟩,⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(9053124804325,9056412118571),(9053124804325,9056412118571)⟩,⟨(112589531555045,112657490595854),(112735716065291,112803799821762)⟩⟩
private theorem minor300Cell23Weight19Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (324841997/5000000000 : ℝ)≤minorWeight p (28669/30000 : ℝ) (28669/30000 : ℝ) (40349/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (28669/30000:ℚ))
    (RatInterval.point_contains (28669/30000:ℚ)) (RatInterval.point_contains (40349/30000:ℚ))
  have h0 : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight19Corner0.range
    (RatInterval.point (28669/30000:ℚ)) (RatInterval.point (28669/30000:ℚ))
    (RatInterval.point (40349/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight19Corner1 : MinorBoxPowers := ⟨⟨(8689240816712,8690818265009),(8689240816712,8690818265009)⟩,⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(13153189270948,13166401085562),(13153189270948,13166401085562)⟩,⟨(194359098765943,194502877603944),(194697279812732,194841393242462)⟩⟩
private theorem minor300Cell23Weight19Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (324841997/5000000000 : ℝ)≤minorWeight p (28669/30000 : ℝ) (40349/30000 : ℝ) (40349/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (28669/30000:ℚ))
    (RatInterval.point_contains (40349/30000:ℚ)) (RatInterval.point_contains (40349/30000:ℚ))
  have h0 : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight19Corner1.range
    (RatInterval.point (28669/30000:ℚ)) (RatInterval.point (40349/30000:ℚ))
    (RatInterval.point (40349/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight19Corner2 : MinorBoxPowers := ⟨⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(8689240816712,8690818265009),(8689240816712,8690818265009)⟩,⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(13153189270948,13166401085562),(13153189270948,13166401085562)⟩,⟨(194359098765943,194502877603944),(194697279812732,194841393242462)⟩⟩
private theorem minor300Cell23Weight19Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (324841997/5000000000 : ℝ)≤minorWeight p (40349/30000 : ℝ) (28669/30000 : ℝ) (40349/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (40349/30000:ℚ))
    (RatInterval.point_contains (28669/30000:ℚ)) (RatInterval.point_contains (40349/30000:ℚ))
  have h0 : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight19Corner2.range
    (RatInterval.point (40349/30000:ℚ)) (RatInterval.point (28669/30000:ℚ))
    (RatInterval.point (40349/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight19Corner3 : MinorBoxPowers := ⟨⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(25002073237127,25031730193210),(25002073237127,25031730193210)⟩,⟨(19103192934725,19148539459328),(19103192934725,19148539459328)⟩,⟨(293207271997863,293454244814677),(293790616367567,294038226195925)⟩⟩
private theorem minor300Cell23Weight19Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (324841997/5000000000 : ℝ)≤minorWeight p (40349/30000 : ℝ) (40349/30000 : ℝ) (40349/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (40349/30000:ℚ))
    (RatInterval.point_contains (40349/30000:ℚ)) (RatInterval.point_contains (40349/30000:ℚ))
  have h0 : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight19Corner3.range
    (RatInterval.point (40349/30000:ℚ)) (RatInterval.point (40349/30000:ℚ))
    (RatInterval.point (40349/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight19 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (324841997/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight19Corner0Sound p hp) (minor300Cell23Weight19Corner1Sound p hp) (minor300Cell23Weight19Corner2Sound p hp) (minor300Cell23Weight19Corner3Sound p hp)

private def minor300Cell23Weight20Corner0 : MinorBoxPowers := ⟨⟨(4247233264840,4251934804939),(4247233264840,4251934804939)⟩,⟨(7855517574329,7857967669375),(7855517574329,7857967669375)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(6780144994627,6789767413092),(6780144994627,6789767413092)⟩,⟨(45257635417532,45274668101842),(45290848214694,45307901682281)⟩⟩
private theorem minor300Cell23Weight20Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263988499/2000000000 : ℝ)≤minorWeight p (22751/30000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22751/30000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((263988499/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight20Corner0.range
    (RatInterval.point (22751/30000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight20Corner1 : MinorBoxPowers := ⟨⟨(4247233264840,4251934804939),(4247233264840,4251934804939)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(7994132074879,8000666513386),(7994132074879,8000666513386)⟩,⟨(60495682549756,60522827258766),(60537071445622,60564245049396)⟩⟩
private theorem minor300Cell23Weight20Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263988499/2000000000 : ℝ)≤minorWeight p (22751/30000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22751/30000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((263988499/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight20Corner1.range
    (RatInterval.point (22751/30000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight20Corner2 : MinorBoxPowers := ⟨⟨(8284782332412,8286796664729),(8284782332412,8286796664729)⟩,⟨(7855517574329,7857967669375),(7855517574329,7857967669375)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(8589392073081,8594160105159),(8589392073081,8594160105159)⟩,⟨(58386386815064,58412068424162),(58414009601878,58439710250013)⟩⟩
private theorem minor300Cell23Weight20Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263988499/2000000000 : ℝ)≤minorWeight p (28231/30000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28231/30000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((263988499/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight20Corner2.range
    (RatInterval.point (28231/30000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight20Corner3 : MinorBoxPowers := ⟨⟨(8284782332412,8286796664729),(8284782332412,8286796664729)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(10126857781818,10127325408169),(10126857781818,10127325408169)⟩,⟨(75135869698879,75173643840474),(75170871954248,75208672422938)⟩⟩
private theorem minor300Cell23Weight20Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263988499/2000000000 : ℝ)≤minorWeight p (28231/30000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28231/30000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((263988499/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight20Corner3.range
    (RatInterval.point (28231/30000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight20 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (263988499/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight20Corner0Sound p hp) (minor300Cell23Weight20Corner1Sound p hp) (minor300Cell23Weight20Corner2Sound p hp) (minor300Cell23Weight20Corner3Sound p hp)

private def minor300Cell23Weight21Corner0 : MinorBoxPowers := ⟨⟨(7855517574329,7857967669375),(7855517574329,7857967669375)⟩,⟨(7855517574329,7857967669375),(7855517574329,7857967669375)⟩,⟨(8284782332412,8286796664729),(8284782332412,8286796664729)⟩,⟨(8429128569166,8434387391794),(8429128569166,8434387391794)⟩,⟨(43383986884727,43399857092457),(43404948461027,43420831564020)⟩⟩
private theorem minor300Cell23Weight21Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (7785709/50000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (28231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (28231/30000:ℚ))
  have h0 : (((7785709/50000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (28231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight21Corner1 : MinorBoxPowers := ⟨⟨(7855517574329,7857967669375),(7855517574329,7857967669375)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(8284782332412,8286796664729),(8284782332412,8286796664729)⟩,⟨(9938366673788,9938590920852),(9938366673788,9938590920852)⟩,⟨(58386386815064,58412068424162),(58414009601878,58439710250013)⟩⟩
private theorem minor300Cell23Weight21Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (7785709/50000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (28231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (28231/30000:ℚ))
  have h0 : (((7785709/50000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (28231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight21Corner2 : MinorBoxPowers := ⟨⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(7855517574329,7857967669375),(7855517574329,7857967669375)⟩,⟨(8284782332412,8286796664729),(8284782332412,8286796664729)⟩,⟨(9938366673788,9938590920852),(9938366673788,9938590920852)⟩,⟨(58386386815064,58412068424162),(58414009601878,58439710250013)⟩⟩
private theorem minor300Cell23Weight21Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (7785709/50000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (28231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (28231/30000:ℚ))
  have h0 : (((7785709/50000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (28231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight21Corner3 : MinorBoxPowers := ⟨⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(12505900570855,12509518834195),(12505900570855,12509518834195)⟩,⟨(8284782332412,8286796664729),(8284782332412,8286796664729)⟩,⟨(11711056761291,11717834332721),(11711056761291,11717834332721)⟩,⟨(75135869698879,75173643840474),(75170871954248,75208672422938)⟩⟩
private theorem minor300Cell23Weight21Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (7785709/50000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (28231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (28231/30000:ℚ))
  have h0 : (((7785709/50000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (28231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight21 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (7785709/50000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight21Corner0Sound p hp) (minor300Cell23Weight21Corner1Sound p hp) (minor300Cell23Weight21Corner2Sound p hp) (minor300Cell23Weight21Corner3Sound p hp)

private theorem minor300Cell23Weight22First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (9499/30000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (9499/30000 : ℝ)
  have h2 : (⟨(9499/30000:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9499/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (17848475459/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(16750778385059/2500000000000:ℚ), (16792048495017/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) (right:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16750778385059/2500000000000:ℚ), (16863442396853/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73167399985937/10000000000000:ℚ), (18482332866951/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(28426496397/1000000000000:ℚ), (17848475459/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) (right:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(232642446513/2000000000000:ℚ), (584858843841/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14399536459651/2000000000000:ℚ), (72766119235239/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14399536459651/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight22Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9499/30000 : ℝ)^p+(37/20 : ℝ)^p) (9499/30000 : ℝ) := by
  let v0 : ℝ := (9499/30000 : ℝ)
  have h0 : (⟨(9499/30000:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9499/30000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(28426496397/1000000000000:ℚ), (17848475459/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) (right:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(16750778385059/2500000000000:ℚ), (16792048495017/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) (right:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33643689252103/5000000000000:ℚ), (16863442396853/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71755680983/9765625000:ℚ), (18482332866951/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(232642446513/2000000000000:ℚ), (584858843841/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(7230809963891/1000000000000:ℚ), (72766119235239/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7230809963891/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight22Data : MinorBoxPowers := ⟨⟨(284264963970,285575607344),(284264963970,285575607344)⟩,⟨(284264963970,285575607344),(284264963970,285575607344)⟩,⟨(67003113540236,67168193980068),(67003113540236,67168193980068)⟩,⟨(803933524612,811363910521),(803933524612,811363910521)⟩,⟨(246133350641969,246329928191616),(247158373147014,247356025542455)⟩⟩

theorem minor300Cell23Weight22 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(8241101/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight22First p hp y hy)
  have boundY : minorWeight p (9499/30000 : ℝ) y (37/20 : ℝ)≤minorWeight p (9499/30000 : ℝ) (9499/30000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (9499/30000 : ℝ) y,minorWeight_swap p (9499/30000 : ℝ) (9499/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9499/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (9499/30000:ℚ)) (RatInterval.point_contains (9499/30000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor300Cell23Weight22Data.range (RatInterval.point (9499/30000:ℚ)) (RatInterval.point (9499/30000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((8241101/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight23First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9499/30000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9499/30000 : ℝ)
  have h2 : (⟨(9499/30000:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9499/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(16750778385059/2500000000000:ℚ), (53480994708611/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) (right:=powerIntervalFromScaled (43/20:ℚ) (106634986440297,106961989417222)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16750778385059/2500000000000:ℚ), (13370248677153/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73167399985937/10000000000000:ℚ), (58615170200639/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(28426496397/1000000000000:ℚ), (17848475459/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) (right:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(232642446513/2000000000000:ℚ), (584858843841/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14399536459651/2000000000000:ℚ), (116067128168713/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14399536459651/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight23Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9499/30000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (9499/30000 : ℝ)
  have h0 : (⟨(9499/30000:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9499/30000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28426496397/1000000000000:ℚ), (17848475459/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) (right:=powerIntervalFromScaled (9499/30000:ℚ) (284264963970,285575607344)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(28426496397/1000000000000:ℚ), (142787803673/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(62083468131/2000000000000:ℚ), (78247716413/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(16750778385059/2500000000000:ℚ), (16792048495017/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) (right:=powerIntervalFromScaled (37/20:ℚ) (67003113540236,67168193980068)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(54835348121329/2000000000000:ℚ), (275120922542359/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-34351313150213/1250000000000:ℚ), (-273863749740993/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-273863749740993/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight23Data : MinorBoxPowers := ⟨⟨(284264963970,285575607344),(284264963970,285575607344)⟩,⟨(67003113540236,67168193980068),(67003113540236,67168193980068)⟩,⟨(0,2),(0,2)⟩,⟨(5564553010366,5576470005832),(5564553010366,5576470005832)⟩,⟨(244399801979973,244594564144308),(245413913825071,245609737604026)⟩⟩

theorem minor300Cell23Weight23 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(228169989/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight23First p hp y hy)
  have boundY : minorWeight p (9499/30000 : ℝ) y (0 : ℝ)≤minorWeight p (9499/30000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9499/30000 : ℝ) y,minorWeight_swap p (9499/30000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(9499/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (9499/30000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight23Data.range (RatInterval.point (9499/30000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((228169989/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell23CertifiedGain0 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 0 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 0 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((118018719/500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(944299473/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((118018719/500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(944299473/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((118018719/500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(944299473/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((118018719/500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(944299473/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((4459827/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(7889933/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3319/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3319/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28704751/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(50781919/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3319/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3319/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28704751/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(50781919/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((118018719/500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(944299473/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((118018719/500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(944299473/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(24751/30000:ℚ), (26231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2004665959/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1603987083/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3319/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3319/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28704751/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(50781919/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((4459827/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(7889933/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3319/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3319/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((28704751/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(50781919/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3319/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3319/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((28704751/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(50781919/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3319/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3319/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((28704751/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(50781919/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3319/30000:ℚ), (5699/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3319/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((4459827/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(7889933/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(32869/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((904260423/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(904260423/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(32869/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((904260423/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(904260423/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(32869/30000:ℚ), (36149/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(32869/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((904260423/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((904260423/10000000000:ℚ):ℚ):ℝ)≤(904260423/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain1 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 1 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 1 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((561670999/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(224704027/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((561670999/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(224704027/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((561670999/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(224704027/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((561670999/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(224704027/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((3375607/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(11943653/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(2369/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(2369/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((72289289/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(15985981/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(2369/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(2369/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((72289289/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(15985981/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((561670999/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(224704027/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((561670999/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(224704027/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(24251/30000:ℚ), (26731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1917162217/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1533972989/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(2369/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(2369/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((72289289/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(15985981/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((3375607/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(11943653/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(2369/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(2369/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((72289289/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(15985981/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(2369/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(2369/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((72289289/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(15985981/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(2369/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(2369/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((72289289/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(15985981/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2369/30000:ℚ), (6649/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2369/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((3375607/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(11943653/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((201648619/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(201648619/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((201648619/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(201648619/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31469/30000:ℚ), (37549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((201648619/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((201648619/2500000000:ℚ):ℚ):ℝ)≤(201648619/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain2 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 2 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 2 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((267512107/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(856174491/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((267512107/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(856174491/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((267512107/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(856174491/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((267512107/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(856174491/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((781983/400000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(17292693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(473/10000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(473/10000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2782703/156250000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(19691653/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(473/10000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(473/10000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2782703/156250000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(19691653/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((267512107/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(856174491/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((267512107/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(856174491/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(7917/10000:ℚ), (9077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1830458417/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1464598949/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(473/10000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(473/10000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2782703/156250000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(19691653/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((781983/400000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(17292693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(473/10000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(473/10000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((2782703/156250000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(19691653/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(473/10000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(473/10000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((2782703/156250000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(19691653/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(473/10000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(473/10000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((2782703/156250000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(19691653/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(473/10000:ℚ), (2533/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(473/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((781983/400000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(17292693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(10023/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((72249401/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(72249401/1000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(10023/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((72249401/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(72249401/1000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(10023/10000:ℚ), (12983/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(10023/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((72249401/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((72249401/1000000000:ℚ):ℚ):ℝ)≤(72249401/1000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell23Weight24Corner0 : MinorBoxPowers := ⟨⟨(7441568357760,7444409997388),(7441568357760,7444409997388)⟩,⟨(7441568357760,7444409997388),(7441568357760,7444409997388)⟩,⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(8112171474955,8118368090535),(8112171474955,8118368090535)⟩,⟨(113864319358790,113933367557469),(114054248873682,114123459650723)⟩⟩
private theorem minor300Cell23Weight24Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (293166107/5000000000 : ℝ)≤minorWeight p (27269/30000 : ℝ) (27269/30000 : ℝ) (41749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (27269/30000:ℚ))
    (RatInterval.point_contains (27269/30000:ℚ)) (RatInterval.point_contains (41749/30000:ℚ))
  have h0 : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight24Corner0.range
    (RatInterval.point (27269/30000:ℚ)) (RatInterval.point (27269/30000:ℚ))
    (RatInterval.point (41749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight24Corner1 : MinorBoxPowers := ⟨⟨(7441568357760,7444409997388),(7441568357760,7444409997388)⟩,⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(12925979882599,12938137634038),(12925979882599,12938137634038)⟩,⟨(218901661473572,219070088323868),(219346530734547,219515410946377)⟩⟩
private theorem minor300Cell23Weight24Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (293166107/5000000000 : ℝ)≤minorWeight p (27269/30000 : ℝ) (41749/30000 : ℝ) (41749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (27269/30000:ℚ))
    (RatInterval.point_contains (41749/30000:ℚ)) (RatInterval.point_contains (41749/30000:ℚ))
  have h0 : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight24Corner1.range
    (RatInterval.point (27269/30000:ℚ)) (RatInterval.point (41749/30000:ℚ))
    (RatInterval.point (41749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight24Corner2 : MinorBoxPowers := ⟨⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(7441568357760,7444409997388),(7441568357760,7444409997388)⟩,⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(12925979882599,12938137634038),(12925979882599,12938137634038)⟩,⟨(218901661473572,219070088323868),(219346530734547,219515410946377)⟩⟩
private theorem minor300Cell23Weight24Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (293166107/5000000000 : ℝ)≤minorWeight p (41749/30000 : ℝ) (27269/30000 : ℝ) (41749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (41749/30000:ℚ))
    (RatInterval.point_contains (27269/30000:ℚ)) (RatInterval.point_contains (41749/30000:ℚ))
  have h0 : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight24Corner2.range
    (RatInterval.point (41749/30000:ℚ)) (RatInterval.point (27269/30000:ℚ))
    (RatInterval.point (41749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight24Corner3 : MinorBoxPowers := ⟨⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(27782975236497,27819726183307),(27782975236497,27819726183307)⟩,⟨(20580608573315,20635092090208),(20580608573315,20635092090208)⟩,⟨(349918491338622,350228666505778),(350694875115590,351005932367379)⟩⟩
private theorem minor300Cell23Weight24Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (293166107/5000000000 : ℝ)≤minorWeight p (41749/30000 : ℝ) (41749/30000 : ℝ) (41749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (41749/30000:ℚ))
    (RatInterval.point_contains (41749/30000:ℚ)) (RatInterval.point_contains (41749/30000:ℚ))
  have h0 : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight24Corner3.range
    (RatInterval.point (41749/30000:ℚ)) (RatInterval.point (41749/30000:ℚ))
    (RatInterval.point (41749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight24 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (293166107/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight24Corner0Sound p hp) (minor300Cell23Weight24Corner1Sound p hp) (minor300Cell23Weight24Corner2Sound p hp) (minor300Cell23Weight24Corner3Sound p hp)

private def minor300Cell23Weight25Corner0 : MinorBoxPowers := ⟨⟨(3964849911275,3969591698535),(3964849911275,3969591698535)⟩,⟨(7467790926345,7470608627539),(7467790926345,7470608627539)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(6499494188701,6509722582063),(6499494188701,6509722582063)⟩,⟨(44880131319951,44896928205151),(44917197487749,44934017490513)⟩⟩
private theorem minor300Cell23Weight25Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1249071363/10000000000 : ℝ)≤minorWeight p (7417/10000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7417/10000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1249071363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight25Corner0.range
    (RatInterval.point (7417/10000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight25Corner1 : MinorBoxPowers := ⟨⟨(3964849911275,3969591698535),(3964849911275,3969591698535)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(7921175500011,7927915570739),(7921175500011,7927915570739)⟩,⟨(63338799251674,63367944985952),(63387336526225,63416516702199)⟩⟩
private theorem minor300Cell23Weight25Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1249071363/10000000000 : ℝ)≤minorWeight p (7417/10000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7417/10000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1249071363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight25Corner1.range
    (RatInterval.point (7417/10000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight25Corner2 : MinorBoxPowers := ⟨⟨(8747551198697,8749063630664),(8747551198697,8749063630664)⟩,⟨(7467790926345,7470608627539),(7467790926345,7470608627539)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(8600761091912,8605493891847),(8600761091912,8605493891847)⟩,⟨(60529242694124,60556410831884),(60559863670196,60587053188884)⟩⟩
private theorem minor300Cell23Weight25Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1249071363/10000000000 : ℝ)≤minorWeight p (9577/10000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9577/10000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1249071363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight25Corner2.range
    (RatInterval.point (9577/10000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight25Corner3 : MinorBoxPowers := ⟨⟨(8747551198697,8749063630664),(8747551198697,8749063630664)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(10480266733184,10482067690922),(10480266733184,10482067690922)⟩,⟨(81122002850911,81164337096368),(81163031721557,81205397611700)⟩⟩
private theorem minor300Cell23Weight25Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1249071363/10000000000 : ℝ)≤minorWeight p (9577/10000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9577/10000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1249071363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight25Corner3.range
    (RatInterval.point (9577/10000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight25 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1249071363/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight25Corner0Sound p hp) (minor300Cell23Weight25Corner1Sound p hp) (minor300Cell23Weight25Corner2Sound p hp) (minor300Cell23Weight25Corner3Sound p hp)

private def minor300Cell23Weight26Corner0 : MinorBoxPowers := ⟨⟨(7467790926345,7470608627539),(7467790926345,7470608627539)⟩,⟨(7467790926345,7470608627539),(7467790926345,7470608627539)⟩,⟨(8747551198697,8749063630664),(8747551198697,8749063630664)⟩,⟨(8132400005245,8138538097870),(8132400005245,8138538097870)⟩,⟨(42440351398738,42455643730179),(42461828919196,42477134345579)⟩⟩
private theorem minor300Cell23Weight26Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1486464611/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (9577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (9577/10000:ℚ))
  have h0 : (((1486464611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (9577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight26Corner1 : MinorBoxPowers := ⟨⟨(7467790926345,7470608627539),(7467790926345,7470608627539)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(8747551198697,8749063630664),(8747551198697,8749063630664)⟩,⟨(9911258600681,9911581038328),(9911258600681,9911581038328)⟩,⟨(60529242694124,60556410831884),(60559863670196,60587053188884)⟩⟩
private theorem minor300Cell23Weight26Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1486464611/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (9577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (9577/10000:ℚ))
  have h0 : (((1486464611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (9577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight26Corner2 : MinorBoxPowers := ⟨⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(7467790926345,7470608627539),(7467790926345,7470608627539)⟩,⟨(8747551198697,8749063630664),(8747551198697,8749063630664)⟩,⟨(9911258600681,9911581038328),(9911258600681,9911581038328)⟩,⟨(60529242694124,60556410831884),(60559863670196,60587053188884)⟩⟩
private theorem minor300Cell23Weight26Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1486464611/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (9577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (9577/10000:ℚ))
  have h0 : (((1486464611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (9577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight26Corner3 : MinorBoxPowers := ⟨⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(13053372503535,13057872917447),(13053372503535,13057872917447)⟩,⟨(8747551198697,8749063630664),(8747551198697,8749063630664)⟩,⟨(12070894981132,12079219785824),(12070894981132,12079219785824)⟩,⟨(81122002850911,81164337096368),(81163031721557,81205397611700)⟩⟩
private theorem minor300Cell23Weight26Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1486464611/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (9577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (9577/10000:ℚ))
  have h0 : (((1486464611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (9577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight26 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1486464611/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight26Corner0Sound p hp) (minor300Cell23Weight26Corner1Sound p hp) (minor300Cell23Weight26Corner2Sound p hp) (minor300Cell23Weight26Corner3Sound p hp)

private theorem minor300Cell23Weight27First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (3483/10000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (3483/10000 : ℝ)
  have h2 : (⟨(3483/10000:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3483/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (76692013261/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6370019057681/1000000000000:ℚ), (31926478732761/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) (right:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6370019057681/1000000000000:ℚ), (64236417531827/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17390152027469/2500000000000:ℚ), (70403113614883/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(76369149247/2000000000000:ℚ), (76692013261/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) (right:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1562512793593/10000000000000:ℚ), (785326215793/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6798995567829/1000000000000:ℚ), (6884060082129/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6798995567829/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight27Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3483/10000 : ℝ)^p+(91/50 : ℝ)^p) (3483/10000 : ℝ) := by
  let v0 : ℝ := (3483/10000 : ℝ)
  have h0 : (⟨(3483/10000:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3483/10000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(76369149247/2000000000000:ℚ), (76692013261/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) (right:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(6370019057681/1000000000000:ℚ), (31926478732761/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) (right:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12816407264609/2000000000000:ℚ), (64236417531827/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13995516732953/2000000000000:ℚ), (70403113614883/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1562512793593/10000000000000:ℚ), (785326215793/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(68406931233179/10000000000000:ℚ), (6884060082129/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (68406931233179/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight27Data : MinorBoxPowers := ⟨⟨(381845746235,383460066305),(381845746235,383460066305)⟩,⟨(381845746235,383460066305),(381845746235,383460066305)⟩,⟨(63700190576810,63852957465522),(63700190576810,63852957465522)⟩,⟨(990745289168,999140097008),(990745289168,999140097008)⟩,⟨(227450876619723,227628054836214),(228374434474880,228552562939970)⟩⟩

theorem minor300Cell23Weight27 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(10981933/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight27First p hp y hy)
  have boundY : minorWeight p (3483/10000 : ℝ) y (91/50 : ℝ)≤minorWeight p (3483/10000 : ℝ) (3483/10000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (3483/10000 : ℝ) y,minorWeight_swap p (3483/10000 : ℝ) (3483/10000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3483/10000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (3483/10000:ℚ)) (RatInterval.point_contains (3483/10000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor300Cell23Weight27Data.range (RatInterval.point (3483/10000:ℚ)) (RatInterval.point (3483/10000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((10981933/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight28First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (3483/10000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (3483/10000 : ℝ)
  have h2 : (⟨(3483/10000:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3483/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6370019057681/1000000000000:ℚ), (111650662453099/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) (right:=powerIntervalFromScaled (109/50:ℚ) (111303155820589,111650662453099)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6370019057681/1000000000000:ℚ), (111650662453101/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17390152027469/2500000000000:ℚ), (122369126048599/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(76369149247/2000000000000:ℚ), (76692013261/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) (right:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1562512793593/10000000000000:ℚ), (785326215793/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6798995567829/1000000000000:ℚ), (60403306627503/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6798995567829/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight28Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3483/10000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (3483/10000 : ℝ)
  have h0 : (⟨(3483/10000:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3483/10000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(76369149247/2000000000000:ℚ), (76692013261/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) (right:=powerIntervalFromScaled (3483/10000:ℚ) (381845746235,383460066305)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(76369149247/2000000000000:ℚ), (383460066307/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(52121944361/1250000000000:ℚ), (420272232673/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6370019057681/1000000000000:ℚ), (31926478732761/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) (right:=powerIntervalFromScaled (91/50:ℚ) (63700190576810,63852957465522)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(130330589920153/5000000000000:ℚ), (261541713778779/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-261124738223891/10000000000000:ℚ), (-260240907607633/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-260240907607633/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight28Data : MinorBoxPowers := ⟨⟨(381845746235,383460066305),(381845746235,383460066305)⟩,⟨(63700190576810,63852957465522),(63700190576810,63852957465522)⟩,⟨(0,2),(0,2)⟩,⟨(6067632225636,6078706151028),(6067632225636,6078706151028)⟩,⟨(225196570266584,225371432964070),(226106900823755,226282697896053)⟩⟩

theorem minor300Cell23Weight28 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(4217639/156250000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight28First p hp y hy)
  have boundY : minorWeight p (3483/10000 : ℝ) y (0 : ℝ)≤minorWeight p (3483/10000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (3483/10000 : ℝ) y,minorWeight_swap p (3483/10000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(3483/10000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (3483/10000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight28Data.range (RatInterval.point (3483/10000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((4217639/156250000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight29Corner0 : MinorBoxPowers := ⟨⟨(6321182998720,6324930093545),(6321182998720,6324930093545)⟩,⟨(6321182998720,6324930093545),(6321182998720,6324930093545)⟩,⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(7227085328021,7235656065646),(7227085328021,7235656065646)⟩,⟨(117204791972196,117276711002803),(117441443110737,117513566430322)⟩⟩
private theorem minor300Cell23Weight29Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (508821439/10000000000 : ℝ)≤minorWeight p (8623/10000 : ℝ) (8623/10000 : ℝ) (14383/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8623/10000:ℚ))
    (RatInterval.point_contains (8623/10000:ℚ)) (RatInterval.point_contains (14383/10000:ℚ))
  have h0 : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight29Corner0.range
    (RatInterval.point (8623/10000:ℚ)) (RatInterval.point (8623/10000:ℚ))
    (RatInterval.point (14383/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight29Corner1 : MinorBoxPowers := ⟨⟨(6321182998720,6324930093545),(6321182998720,6324930093545)⟩,⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(12650584453973,12661484327228),(12650584453973,12661484327228)⟩,⟨(247854765421547,248053148664125),(248426241117455,248625224474917)⟩⟩
private theorem minor300Cell23Weight29Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (508821439/10000000000 : ℝ)≤minorWeight p (8623/10000 : ℝ) (14383/10000 : ℝ) (14383/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8623/10000:ℚ))
    (RatInterval.point_contains (14383/10000:ℚ)) (RatInterval.point_contains (14383/10000:ℚ))
  have h0 : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight29Corner1.range
    (RatInterval.point (8623/10000:ℚ)) (RatInterval.point (14383/10000:ℚ))
    (RatInterval.point (14383/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight29Corner2 : MinorBoxPowers := ⟨⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(6321182998720,6324930093545),(6321182998720,6324930093545)⟩,⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(12650584453973,12661484327228),(12650584453973,12661484327228)⟩,⟨(247854765421547,248053148664125),(248426241117455,248625224474917)⟩⟩
private theorem minor300Cell23Weight29Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (508821439/10000000000 : ℝ)≤minorWeight p (14383/10000 : ℝ) (8623/10000 : ℝ) (14383/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (14383/10000:ℚ))
    (RatInterval.point_contains (8623/10000:ℚ)) (RatInterval.point_contains (14383/10000:ℚ))
  have h0 : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight29Corner2.range
    (RatInterval.point (14383/10000:ℚ)) (RatInterval.point (8623/10000:ℚ))
    (RatInterval.point (14383/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight29Corner3 : MinorBoxPowers := ⟨⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(30765968677807,30810730233040),(30765968677807,30810730233040)⟩,⟨(22117868176045,22182273778754),(22117868176045,22182273778754)⟩,⟨(415169956916203,415555680750300),(416183167381744,416570085625534)⟩⟩
private theorem minor300Cell23Weight29Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (508821439/10000000000 : ℝ)≤minorWeight p (14383/10000 : ℝ) (14383/10000 : ℝ) (14383/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (14383/10000:ℚ))
    (RatInterval.point_contains (14383/10000:ℚ)) (RatInterval.point_contains (14383/10000:ℚ))
  have h0 : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight29Corner3.range
    (RatInterval.point (14383/10000:ℚ)) (RatInterval.point (14383/10000:ℚ))
    (RatInterval.point (14383/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight29 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (508821439/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight29Corner0Sound p hp) (minor300Cell23Weight29Corner1Sound p hp) (minor300Cell23Weight29Corner2Sound p hp) (minor300Cell23Weight29Corner3Sound p hp)

private def minor300Cell23Weight30Corner0 : MinorBoxPowers := ⟨⟨(3695458133946,3700214107411),(3695458133946,3700214107411)⟩,⟨(7093231227228,7096379378480),(7093231227228,7096379378480)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(6225158102755,6235936179242),(6225158102755,6235936179242)⟩,⟨(44633063316890,44649706305152),(44673984182101,44690652636168)⟩⟩
private theorem minor300Cell23Weight30Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (589836281/5000000000 : ℝ)≤minorWeight p (21751/30000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (21751/30000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((589836281/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight30Corner0.range
    (RatInterval.point (21751/30000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight30Corner1 : MinorBoxPowers := ⟨⟨(3695458133946,3700214107411),(3695458133946,3700214107411)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(7842912970576,7849870909241),(7842912970576,7849870909241)⟩,⟨(66396157466514,66427490501985),(66452439062294,66483812697060)⟩⟩
private theorem minor300Cell23Weight30Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (589836281/5000000000 : ℝ)≤minorWeight p (21751/30000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (21751/30000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((589836281/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight30Corner1.range
    (RatInterval.point (21751/30000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight30Corner2 : MinorBoxPowers := ⟨⟨(9227511748240,9228470263053),(9227511748240,9228470263053)⟩,⟨(7093231227228,7096379378480),(7093231227228,7096379378480)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(8606722827138,8611437130031),(8606722827138,8611437130031)⟩,⟨(62866253172921,62895064077822),(62899865417526,62928700109683)⟩⟩
private theorem minor300Cell23Weight30Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (589836281/5000000000 : ℝ)≤minorWeight p (29231/30000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (29231/30000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((589836281/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight30Corner2.range
    (RatInterval.point (29231/30000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight30Corner3 : MinorBoxPowers := ⟨⟨(9227511748240,9228470263053),(9227511748240,9228470263053)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(10840179865662,10843383731131),(10840179865662,10843383731131)⟩,⟨(87489680164369,87536986025066),(87537307050389,87584650542575)⟩⟩
private theorem minor300Cell23Weight30Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (589836281/5000000000 : ℝ)≤minorWeight p (29231/30000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (29231/30000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((589836281/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight30Corner3.range
    (RatInterval.point (29231/30000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight30 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (589836281/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight30Corner0Sound p hp) (minor300Cell23Weight30Corner1Sound p hp) (minor300Cell23Weight30Corner2Sound p hp) (minor300Cell23Weight30Corner3Sound p hp)

private def minor300Cell23Weight31Corner0 : MinorBoxPowers := ⟨⟨(7093231227228,7096379378480),(7093231227228,7096379378480)⟩,⟨(7093231227228,7096379378480),(7093231227228,7096379378480)⟩,⟨(9227511748240,9228470263053),(9227511748240,9228470263053)⟩,⟨(7841444869204,7848406867712),(7841444869204,7848406867712)⟩,⟨(41634789387956,41649592534102),(41656420494874,41671236726267)⟩⟩
private theorem minor300Cell23Weight31Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1419957067/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (29231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (29231/30000:ℚ))
  have h0 : (((1419957067/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (29231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight31Corner1 : MinorBoxPowers := ⟨⟨(7093231227228,7096379378480),(7093231227228,7096379378480)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(9227511748240,9228470263053),(9227511748240,9228470263053)⟩,⟨(9879230158913,9879668262132),(9879230158913,9879668262132)⟩,⟨(62866253172921,62895064077822),(62899865417526,62928700109683)⟩⟩
private theorem minor300Cell23Weight31Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1419957067/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (29231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (29231/30000:ℚ))
  have h0 : (((1419957067/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (29231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight31Corner2 : MinorBoxPowers := ⟨⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(7093231227228,7096379378480),(7093231227228,7096379378480)⟩,⟨(9227511748240,9228470263053),(9227511748240,9228470263053)⟩,⟨(9879230158913,9879668262132),(9879230158913,9879668262132)⟩,⟨(62866253172921,62895064077822),(62899865417526,62928700109683)⟩⟩
private theorem minor300Cell23Weight31Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1419957067/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (29231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (29231/30000:ℚ))
  have h0 : (((1419957067/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (29231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight31Corner3 : MinorBoxPowers := ⟨⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(13616834644025,13622274039817),(13616834644025,13622274039817)⟩,⟨(9227511748240,9228470263053),(9227511748240,9228470263053)⟩,⟨(12436644355342,12446582251199),(12436644355342,12446582251199)⟩,⟨(87489680164369,87536986025066),(87537307050389,87584650542575)⟩⟩
private theorem minor300Cell23Weight31Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1419957067/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (29231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (29231/30000:ℚ))
  have h0 : (((1419957067/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (29231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight31 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1419957067/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight31Corner0Sound p hp) (minor300Cell23Weight31Corner1Sound p hp) (minor300Cell23Weight31Corner2Sound p hp) (minor300Cell23Weight31Corner3Sound p hp)

private theorem minor300Cell23Weight32First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (11399/30000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (11399/30000 : ℝ)
  have h2 : (⟨(11399/30000:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11399/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (250924511337/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15127305596903/2500000000000:ℚ), (60650304261669/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) (right:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15127305596903/2500000000000:ℚ), (61152153284343/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8259508855909/1250000000000:ℚ), (1675568999991/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(62488784593/1250000000000:ℚ), (250924511337/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) (right:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(511408213109/2500000000000:ℚ), (2055573596873/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(64020497250399/10000000000000:ℚ), (16244281786801/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (64020497250399/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight32Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11399/30000 : ℝ)^p+(179/100 : ℝ)^p) (11399/30000 : ℝ) := by
  let v0 : ℝ := (11399/30000 : ℝ)
  have h0 : (⟨(11399/30000:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11399/30000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(62488784593/1250000000000:ℚ), (250924511337/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) (right:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15127305596903/2500000000000:ℚ), (60650304261669/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) (right:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15252283166089/2500000000000:ℚ), (61152153284343/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16655493217369/2500000000000:ℚ), (1675568999991/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(511408213109/2500000000000:ℚ), (2055573596873/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(64566399272603/10000000000000:ℚ), (16244281786801/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (64566399272603/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight32Data : MinorBoxPowers := ⟨⟨(499910276744,501849022674),(499910276744,501849022674)⟩,⟨(499910276744,501849022674),(499910276744,501849022674)⟩,⟨(60509222387612,60650304261669),(60509222387612,60650304261669)⟩,⟨(1198952930877,1208270492754),(1198952930877,1208270492754)⟩,⟨(210243720429615,210403369547639),(211075104829718,211235593031493)⟩⟩

theorem minor300Cell23Weight32 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(7183749/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight32First p hp y hy)
  have boundY : minorWeight p (11399/30000 : ℝ) y (179/100 : ℝ)≤minorWeight p (11399/30000 : ℝ) (11399/30000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (11399/30000 : ℝ) y,minorWeight_swap p (11399/30000 : ℝ) (11399/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11399/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (11399/30000:ℚ)) (RatInterval.point_contains (11399/30000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor300Cell23Weight32Data.range (RatInterval.point (11399/30000:ℚ)) (RatInterval.point (11399/30000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((7183749/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight33First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (11399/30000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (11399/30000 : ℝ)
  have h2 : (⟨(11399/30000:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11399/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15127305596903/2500000000000:ℚ), (58238272430693/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) (right:=powerIntervalFromScaled (221/100:ℚ) (116107670087296,116476544861386)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15127305596903/2500000000000:ℚ), (29119136215347/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8259508855909/1250000000000:ℚ), (63829146584041/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(62488784593/1250000000000:ℚ), (250924511337/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) (right:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(511408213109/2500000000000:ℚ), (2055573596873/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(64020497250399/10000000000000:ℚ), (62806330157823/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (64020497250399/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight33Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11399/30000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (11399/30000 : ℝ)
  have h0 : (⟨(11399/30000:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11399/30000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(62488784593/1250000000000:ℚ), (250924511337/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) (right:=powerIntervalFromScaled (11399/30000:ℚ) (499910276744,501849022674)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(62488784593/1250000000000:ℚ), (125462255669/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(136475505551/2500000000000:ℚ), (550026528853/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15127305596903/2500000000000:ℚ), (60650304261669/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) (right:=powerIntervalFromScaled (179/100:ℚ) (60509222387612,60650304261669)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(61900934502527/2500000000000:ℚ), (248423646255797/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-247877744233593/10000000000000:ℚ), (-49410742296251/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-49410742296251/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight33Data : MinorBoxPowers := ⟨⟨(499910276744,501849022674),(499910276744,501849022674)⟩,⟨(60509222387612,60650304261669),(60509222387612,60650304261669)⟩,⟨(0,2),(0,2)⟩,⟨(6554325248518,6564438662441),(6554325248518,6564438662441)⟩,⟨(207386755759117,207543527726645),(208202500948041,208360093428728)⟩⟩

theorem minor300Cell23Weight33 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(316531239/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight33First p hp y hy)
  have boundY : minorWeight p (11399/30000 : ℝ) y (0 : ℝ)≤minorWeight p (11399/30000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (11399/30000 : ℝ) y,minorWeight_swap p (11399/30000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(11399/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (11399/30000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight33Data.range (RatInterval.point (11399/30000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((316531239/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight34Corner0 : MinorBoxPowers := ⟨⟨(5320940657854,5325279852080),(5320940657854,5325279852080)⟩,⟨(5320940657854,5325279852080),(5320940657854,5325279852080)⟩,⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(6397303662536,6407741840143),(6397303662536,6407741840143)⟩,⟨(122650851389872,122727501441888),(122938820990175,123015722906129)⟩⟩
private theorem minor300Cell23Weight34Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (436105723/10000000000 : ℝ)≤minorWeight p (24469/30000 : ℝ) (24469/30000 : ℝ) (44549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24469/30000:ℚ))
    (RatInterval.point_contains (24469/30000:ℚ)) (RatInterval.point_contains (44549/30000:ℚ))
  have h0 : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight34Corner0.range
    (RatInterval.point (24469/30000:ℚ)) (RatInterval.point (24469/30000:ℚ))
    (RatInterval.point (44549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight34Corner1 : MinorBoxPowers := ⟨⟨(5320940657854,5325279852080),(5320940657854,5325279852080)⟩,⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(12327276720683,12336728063239),(12327276720683,12336728063239)⟩,⟨(281710277310834,281944755258918),(282431903053121,282667161865449)⟩⟩
private theorem minor300Cell23Weight34Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (436105723/10000000000 : ℝ)≤minorWeight p (24469/30000 : ℝ) (44549/30000 : ℝ) (44549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24469/30000:ℚ))
    (RatInterval.point_contains (44549/30000:ℚ)) (RatInterval.point_contains (44549/30000:ℚ))
  have h0 : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight34Corner1.range
    (RatInterval.point (24469/30000:ℚ)) (RatInterval.point (44549/30000:ℚ))
    (RatInterval.point (44549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight34Corner2 : MinorBoxPowers := ⟨⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(5320940657854,5325279852080),(5320940657854,5325279852080)⟩,⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(12327276720683,12336728063239),(12327276720683,12336728063239)⟩,⟨(281710277310834,281944755258918),(282431903053121,282667161865449)⟩⟩
private theorem minor300Cell23Weight34Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (436105723/10000000000 : ℝ)≤minorWeight p (44549/30000 : ℝ) (24469/30000 : ℝ) (44549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (44549/30000:ℚ))
    (RatInterval.point_contains (24469/30000:ℚ)) (RatInterval.point_contains (44549/30000:ℚ))
  have h0 : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight34Corner2.range
    (RatInterval.point (44549/30000:ℚ)) (RatInterval.point (24469/30000:ℚ))
    (RatInterval.point (44549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight34Corner3 : MinorBoxPowers := ⟨⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(33958465090930,34012215250436),(33958465090930,34012215250436)⟩,⟨(23715336094904,23790469756428),(23715336094904,23790469756428)⟩,⟨(489906962223782,490382352039304),(491207740478299,491684717460215)⟩⟩
private theorem minor300Cell23Weight34Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (436105723/10000000000 : ℝ)≤minorWeight p (44549/30000 : ℝ) (44549/30000 : ℝ) (44549/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (44549/30000:ℚ))
    (RatInterval.point_contains (44549/30000:ℚ)) (RatInterval.point_contains (44549/30000:ℚ))
  have h0 : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight34Corner3.range
    (RatInterval.point (44549/30000:ℚ)) (RatInterval.point (44549/30000:ℚ))
    (RatInterval.point (44549/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight34 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (436105723/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight34Corner0Sound p hp) (minor300Cell23Weight34Corner1Sound p hp) (minor300Cell23Weight34Corner2Sound p hp) (minor300Cell23Weight34Corner3Sound p hp)

private def minor300Cell23Weight35Corner0 : MinorBoxPowers := ⟨⟨(3438738325008,3443484214470),(3438738325008,3443484214470)⟩,⟨(6731600793941,6735043767024),(6731600793941,6735043767024)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(5957113907589,5968386526454),(5957113907589,5968386526454)⟩,⟨(44514597118470,44531166435822),(44559403158588,44576000330366)⟩⟩
private theorem minor300Cell23Weight35Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1112047777/10000000000 : ℝ)≤minorWeight p (21251/30000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (21251/30000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1112047777/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight35Corner0.range
    (RatInterval.point (21251/30000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight35Corner1 : MinorBoxPowers := ⟨⟨(3438738325008,3443484214470),(3438738325008,3443484214470)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(7759359051841,7766546450793),(7759359051841,7766546450793)⟩,⟨(69676969242943,69710688469472),(69741644159876,69775410818936)⟩⟩
private theorem minor300Cell23Weight35Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1112047777/10000000000 : ℝ)≤minorWeight p (21251/30000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (21251/30000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1112047777/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight35Corner1.range
    (RatInterval.point (21251/30000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight35Corner2 : MinorBoxPowers := ⟨⟨(9724992157083,9725342539662),(9724992157083,9725342539662)⟩,⟨(6731600793941,6735043767024),(6731600793941,6735043767024)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(8607276293545,8611988878476),(8607276293545,8611988878476)⟩,⟨(65405766647011,65436387210230),(65442368634413,65473015462336)⟩⟩
private theorem minor300Cell23Weight35Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1112047777/10000000000 : ℝ)≤minorWeight p (29731/30000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (29731/30000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1112047777/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight35Corner2.range
    (RatInterval.point (29731/30000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight35Corner3 : MinorBoxPowers := ⟨⟨(9724992157083,9725342539662),(9724992157083,9725342539662)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(11206615282359,11211292625268),(11206615282359,11211292625268)⟩,⟨(94257249497157,94309965830895),(94312081357387,94364842034737)⟩⟩
private theorem minor300Cell23Weight35Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1112047777/10000000000 : ℝ)≤minorWeight p (29731/30000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (29731/30000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1112047777/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight35Corner3.range
    (RatInterval.point (29731/30000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight35 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1112047777/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight35Corner0Sound p hp) (minor300Cell23Weight35Corner1Sound p hp) (minor300Cell23Weight35Corner2Sound p hp) (minor300Cell23Weight35Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell23CertifiedGain3 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 3 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 3 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((217453873/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((217453873/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((217453873/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((217453873/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31876133/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1632316817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31876133/156250000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1632316817/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((217453873/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((217453873/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31876133/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1632316817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31876133/156250000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1632316817/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((217453873/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((217453873/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1709861/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(6049871/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(469/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(469/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((215743447/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(190837159/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(469/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(469/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((215743447/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(190837159/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31876133/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1632316817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31876133/156250000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1632316817/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((217453873/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((217453873/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(23251/30000:ℚ), (27731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((217453873/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((217453873/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(34798137/250000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(469/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(469/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((215743447/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(190837159/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1709861/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(6049871/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(469/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(469/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((215743447/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(190837159/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(469/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(469/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((215743447/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(190837159/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(469/30000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(469/30000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((215743447/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(190837159/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(469/30000:ℚ), (8549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1709861/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(6049871/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28669/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((324841997/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(324841997/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28669/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((324841997/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(324841997/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28669/30000:ℚ), (40349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28669/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((324841997/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((324841997/5000000000:ℚ):ℚ):ℝ)≤(324841997/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain4 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 4 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 4 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1946118639/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(7785709/50000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1946118639/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(7785709/50000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1946118639/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(7785709/50000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1946118639/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(7785709/50000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(37/20 : ℝ) := by norm_num
    have hPow : 0<(37/20 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(37/20 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(37/20 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((37266611/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(8241101/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((257948609/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(228169989/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((257948609/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(228169989/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1946118639/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(7785709/50000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1946118639/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(7785709/50000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(22751/30000:ℚ), (28231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1649666519/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(263988499/2000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((257948609/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(228169989/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(37/20 : ℝ) := by norm_num
    have hPow : 0<(37/20 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(37/20 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(37/20 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((37266611/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(8241101/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((257948609/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(228169989/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((257948609/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(228169989/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((257948609/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(228169989/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (9499/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(37/20 : ℝ) := by norm_num
    have hPow : 0<(37/20 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(37/20 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(37/20 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((37266611/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(8241101/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(27269/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293166107/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(293166107/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(27269/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293166107/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(293166107/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(27269/30000:ℚ), (41749/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(27269/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293166107/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((293166107/5000000000:ℚ):ℚ):ℝ)≤(293166107/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain5 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/2:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 5 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 5 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31221833/200000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31221833/200000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31221833/200000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31221833/200000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1857786161/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1486464611/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1857786161/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1486464611/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31221833/200000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31221833/200000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1857786161/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1486464611/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1857786161/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1486464611/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31221833/200000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31221833/200000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(91/50 : ℝ) := by norm_num
    have hPow : 0<(91/50 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(91/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(91/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((49660771/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(10981933/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((122063/4000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(4217639/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((122063/4000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(4217639/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1857786161/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1486464611/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1857786161/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1486464611/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31221833/200000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31221833/200000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(7417/10000:ℚ), (9577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((31221833/200000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((31221833/200000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1249071363/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((122063/4000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(4217639/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(91/50 : ℝ) := by norm_num
    have hPow : 0<(91/50 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(91/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(91/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((49660771/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(10981933/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((122063/4000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(4217639/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((122063/4000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(4217639/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((122063/4000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(4217639/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (3483/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(91/50 : ℝ) := by norm_num
    have hPow : 0<(91/50 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(91/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(91/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((49660771/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(10981933/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(8623/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((508821439/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(508821439/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(8623/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((508821439/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(508821439/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(8623/10000:ℚ), (14383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(8623/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((508821439/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((508821439/10000000000:ℚ):ℚ):ℝ)≤(508821439/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell23Weight36Corner0 : MinorBoxPowers := ⟨⟨(6731600793941,6735043767024),(6731600793941,6735043767024)⟩,⟨(6731600793941,6735043767024),(6731600793941,6735043767024)⟩,⟨(9724992157083,9725342539662),(9724992157083,9725342539662)⟩,⟨(7556244765509,7563976240155),(7556244765509,7563976240155)⟩,⟨(40963866568888,40978265254335),(40985301577556,40999713142795)⟩⟩
private theorem minor300Cell23Weight36Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1357319049/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (29731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (29731/30000:ℚ))
  have h0 : (((1357319049/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (29731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight36Corner1 : MinorBoxPowers := ⟨⟨(6731600793941,6735043767024),(6731600793941,6735043767024)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(9724992157083,9725342539662),(9724992157083,9725342539662)⟩,⟨(9842285564574,9842856618197),(9842285564574,9842856618197)⟩,⟨(65405766647011,65436387210230),(65442368634413,65473015462336)⟩⟩
private theorem minor300Cell23Weight36Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1357319049/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (29731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (29731/30000:ℚ))
  have h0 : (((1357319049/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (29731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight36Corner2 : MinorBoxPowers := ⟨⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(6731600793941,6735043767024),(6731600793941,6735043767024)⟩,⟨(9724992157083,9725342539662),(9724992157083,9725342539662)⟩,⟨(9842285564574,9842856618197),(9842285564574,9842856618197)⟩,⟨(65405766647011,65436387210230),(65442368634413,65473015462336)⟩⟩
private theorem minor300Cell23Weight36Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1357319049/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (29731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (29731/30000:ℚ))
  have h0 : (((1357319049/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (29731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight36Corner3 : MinorBoxPowers := ⟨⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(14196527436326,14202964390363),(14196527436326,14202964390363)⟩,⟨(9724992157083,9725342539662),(9724992157083,9725342539662)⟩,⟨(12808319768648,12819937434637),(12808319768648,12819937434637)⟩,⟨(94257249497157,94309965830895),(94312081357387,94364842034737)⟩⟩
private theorem minor300Cell23Weight36Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1357319049/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (29731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (29731/30000:ℚ))
  have h0 : (((1357319049/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (29731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight36 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1357319049/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight36Corner0Sound p hp) (minor300Cell23Weight36Corner1Sound p hp) (minor300Cell23Weight36Corner2Sound p hp) (minor300Cell23Weight36Corner3Sound p hp)

private theorem minor300Cell23Weight37First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (12349/30000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (12349/30000 : ℝ)
  have h2 : (⟨(12349/30000:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12349/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (25711449937/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(57428195330841/10000000000000:ℚ), (57558202072057/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) (right:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57428195330841/10000000000000:ℚ), (29100494160241/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31355794650639/5000000000000:ℚ), (63788283199249/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(640508089489/10000000000000:ℚ), (25711449937/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) (right:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(655239775547/2500000000000:ℚ), (2632852473549/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(60078736827729/10000000000000:ℚ), (61167324097061/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (60078736827729/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight37Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((12349/30000 : ℝ)^p+(44/25 : ℝ)^p) (12349/30000 : ℝ) := by
  let v0 : ℝ := (12349/30000 : ℝ)
  have h0 : (⟨(12349/30000:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12349/30000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(640508089489/10000000000000:ℚ), (25711449937/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) (right:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(57428195330841/10000000000000:ℚ), (57558202072057/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) (right:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5806870342033/1000000000000:ℚ), (29100494160241/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12682204827/2000000000:ℚ), (63788283199249/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(655239775547/2500000000000:ℚ), (2632852473549/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(60778171661451/10000000000000:ℚ), (61167324097061/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (60778171661451/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight37Data : MinorBoxPowers := ⟨⟨(640508089489,642786248425),(640508089489,642786248425)⟩,⟨(640508089489,642786248425),(640508089489,642786248425)⟩,⟨(57428195330841,57558202072057),(57428195330841,57558202072057)⟩,⟨(1428917301355,1439100123387),(1428917301355,1439100123387)⟩,⟨(194446961173281,194590826927048),(195194756590754,195339362483510)⟩⟩

theorem minor300Cell23Weight37 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(37004953/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight37First p hp y hy)
  have boundY : minorWeight p (12349/30000 : ℝ) y (44/25 : ℝ)≤minorWeight p (12349/30000 : ℝ) (12349/30000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (12349/30000 : ℝ) y,minorWeight_swap p (12349/30000 : ℝ) (12349/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(12349/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (12349/30000:ℚ)) (RatInterval.point_contains (12349/30000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor300Cell23Weight37Data.range (RatInterval.point (12349/30000:ℚ)) (RatInterval.point (12349/30000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((37004953/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight38First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (12349/30000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (12349/30000 : ℝ)
  have h2 : (⟨(12349/30000:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12349/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(57428195330841/10000000000000:ℚ), (121441707467003/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) (right:=powerIntervalFromScaled (56/25:ℚ) (121050579452069,121441707467003)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57428195330841/10000000000000:ℚ), (24288341493401/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31355794650639/5000000000000:ℚ), (66550055691919/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(640508089489/10000000000000:ℚ), (25711449937/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) (right:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(655239775547/2500000000000:ℚ), (2632852473549/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(60078736827729/10000000000000:ℚ), (2609583045633/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (60078736827729/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight38Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((12349/30000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (12349/30000 : ℝ)
  have h0 : (⟨(12349/30000:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12349/30000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(640508089489/10000000000000:ℚ), (25711449937/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) (right:=powerIntervalFromScaled (12349/30000:ℚ) (640508089489,642786248425)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(640508089489/10000000000000:ℚ), (642786248427/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(699434833721/10000000000000:ℚ), (176123432069/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(57428195330841/10000000000000:ℚ), (57558202072057/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) (right:=powerIntervalFromScaled (44/25:ℚ) (57428195330841,57558202072057)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(234996175293801/10000000000000:ℚ), (117879197843573/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-9402358434137/400000000000:ℚ), (-9371667262621/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-9371667262621/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight38Data : MinorBoxPowers := ⟨⟨(640508089489,642786248425),(640508089489,642786248425)⟩,⟨(57428195330841,57558202072057),(57428195330841,57558202072057)⟩,⟨(0,2),(0,2)⟩,⟨(7024015015044,7033076453487),(7024015015044,7033076453487)⟩,⟨(190903421349289,191043789646437),(191633117146324,191774204318008)⟩⟩

theorem minor300Cell23Weight38 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(46051273/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight38First p hp y hy)
  have boundY : minorWeight p (12349/30000 : ℝ) y (0 : ℝ)≤minorWeight p (12349/30000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (12349/30000 : ℝ) y,minorWeight_swap p (12349/30000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(12349/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (12349/30000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight38Data.range (RatInterval.point (12349/30000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((46051273/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight39Corner0 : MinorBoxPowers := ⟨⟨(4433734307125,4438395859752),(4433734307125,4438395859752)⟩,⟨(4433734307125,4438395859752),(4433734307125,4438395859752)⟩,⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(5622238585350,5634067051710),(5622238585350,5634067051710)⟩,⟨(130282406657603,130365787219577),(130627948620970,130711636616827)⟩⟩
private theorem minor300Cell23Weight39Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (371108173/10000000000 : ℝ)≤minorWeight p (23069/30000 : ℝ) (23069/30000 : ℝ) (45949/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (23069/30000:ℚ))
    (RatInterval.point_contains (23069/30000:ℚ)) (RatInterval.point_contains (45949/30000:ℚ))
  have h0 : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight39Corner0.range
    (RatInterval.point (23069/30000:ℚ)) (RatInterval.point (23069/30000:ℚ))
    (RatInterval.point (45949/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight39Corner1 : MinorBoxPowers := ⟨⟨(4433734307125,4438395859752),(4433734307125,4438395859752)⟩,⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(11956389584161,11964217700567),(11956389584161,11964217700567)⟩,⟨(321002743294021,321280380637425),(321902073234995,322180713059319)⟩⟩
private theorem minor300Cell23Weight39Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (371108173/10000000000 : ℝ)≤minorWeight p (23069/30000 : ℝ) (45949/30000 : ℝ) (45949/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (23069/30000:ℚ))
    (RatInterval.point_contains (45949/30000:ℚ)) (RatInterval.point_contains (45949/30000:ℚ))
  have h0 : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight39Corner1.range
    (RatInterval.point (23069/30000:ℚ)) (RatInterval.point (45949/30000:ℚ))
    (RatInterval.point (45949/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight39Corner2 : MinorBoxPowers := ⟨⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(4433734307125,4438395859752),(4433734307125,4438395859752)⟩,⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(11956389584161,11964217700567),(11956389584161,11964217700567)⟩,⟨(321002743294021,321280380637425),(321902073234995,322180713059319)⟩⟩
private theorem minor300Cell23Weight39Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (371108173/10000000000 : ℝ)≤minorWeight p (45949/30000 : ℝ) (23069/30000 : ℝ) (45949/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (45949/30000:ℚ))
    (RatInterval.point_contains (23069/30000:ℚ)) (RatInterval.point_contains (45949/30000:ℚ))
  have h0 : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight39Corner2.range
    (RatInterval.point (45949/30000:ℚ)) (RatInterval.point (23069/30000:ℚ))
    (RatInterval.point (45949/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight39Corner3 : MinorBoxPowers := ⟨⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(37367898169508,37431677463946),(37367898169508,37431677463946)⟩,⟨(25373367156666,25460055281091),(25373367156666,25460055281091)⟩,⟨(575144199894007,575725316603889),(576790973633879,577374165640126)⟩⟩
private theorem minor300Cell23Weight39Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (371108173/10000000000 : ℝ)≤minorWeight p (45949/30000 : ℝ) (45949/30000 : ℝ) (45949/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (45949/30000:ℚ))
    (RatInterval.point_contains (45949/30000:ℚ)) (RatInterval.point_contains (45949/30000:ℚ))
  have h0 : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight39Corner3.range
    (RatInterval.point (45949/30000:ℚ)) (RatInterval.point (45949/30000:ℚ))
    (RatInterval.point (45949/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight39 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (371108173/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight39Corner0Sound p hp) (minor300Cell23Weight39Corner1Sound p hp) (minor300Cell23Weight39Corner2Sound p hp) (minor300Cell23Weight39Corner3Sound p hp)

private def minor300Cell23Weight40Corner0 : MinorBoxPowers := ⟨⟨(3194371581261,3199084874146),(3194371581261,3199084874146)⟩,⟨(6382662325587,6386366001869),(6382662325587,6386366001869)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(5695338429666,5707051615453),(5695338429666,5707051615453)⟩,⟨(44523354133467,44539928893881),(44572104564860,44588709634723)⟩⟩
private theorem minor300Cell23Weight40Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (523221547/5000000000 : ℝ)≤minorWeight p (6917/10000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6917/10000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((523221547/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight40Corner0.range
    (RatInterval.point (6917/10000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight40Corner1 : MinorBoxPowers := ⟨⟨(3194371581261,3199084874146),(3194371581261,3199084874146)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(7670529532820,7677957287932),(7670529532820,7677957287932)⟩,⟨(73190825846638,73227143462290),(73264598755254,73300971381903)⟩⟩
private theorem minor300Cell23Weight40Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (523221547/5000000000 : ℝ)≤minorWeight p (6917/10000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6917/10000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((523221547/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight40Corner1.range
    (RatInterval.point (6917/10000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight40Corner2 : MinorBoxPowers := ⟨⟨(10240006951684,10240321140659),(10240006951684,10240321140659)⟩,⟨(6382662325587,6386366001869),(6382662325587,6386366001869)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(8602421399718,8607149049847),(8602421399718,8607149049847)⟩,⟨(68155479500200,68188087217072),(68197360379848,68229998579868)⟩⟩
private theorem minor300Cell23Weight40Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (523221547/5000000000 : ℝ)≤minorWeight p (10077/10000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (10077/10000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((523221547/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight40Corner2.range
    (RatInterval.point (10077/10000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight40Corner3 : MinorBoxPowers := ⟨⟨(10240006951684,10240321140659),(10240006951684,10240321140659)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(11579590869066,11585813242741),(11579590869066,11585813242741)⟩,⟨(101442317162163,101500910315783),(101507681795935,101566329009467)⟩⟩
private theorem minor300Cell23Weight40Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (523221547/5000000000 : ℝ)≤minorWeight p (10077/10000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (10077/10000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((523221547/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight40Corner3.range
    (RatInterval.point (10077/10000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight40 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (523221547/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight40Corner0Sound p hp) (minor300Cell23Weight40Corner1Sound p hp) (minor300Cell23Weight40Corner2Sound p hp) (minor300Cell23Weight40Corner3Sound p hp)

private def minor300Cell23Weight41Corner0 : MinorBoxPowers := ⟨⟨(6382662325587,6386366001869),(6382662325587,6386366001869)⟩,⟨(6382662325587,6386366001869),(6382662325587,6386366001869)⟩,⟨(10240006951684,10240321140659),(10240006951684,10240321140659)⟩,⟨(7276781047786,7285228513558),(7276781047786,7285228513558)⟩,⟨(40423706849551,40437781893015),(40446457114836,40460545753203)⟩⟩
private theorem minor300Cell23Weight41Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1298258593/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (10077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (10077/10000:ℚ))
  have h0 : (((1298258593/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (10077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight41Corner1 : MinorBoxPowers := ⟨⟨(6382662325587,6386366001869),(6382662325587,6386366001869)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(10240006951684,10240321140659),(10240006951684,10240321140659)⟩,⟨(9800429705838,9801150774329),(9800429705838,9801150774329)⟩,⟨(68155479500200,68188087217072),(68197360379848,68229998579868)⟩⟩
private theorem minor300Cell23Weight41Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1298258593/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (10077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (10077/10000:ℚ))
  have h0 : (((1298258593/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (10077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight41Corner2 : MinorBoxPowers := ⟨⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(6382662325587,6386366001869),(6382662325587,6386366001869)⟩,⟨(10240006951684,10240321140659),(10240006951684,10240321140659)⟩,⟨(9800429705838,9801150774329),(9800429705838,9801150774329)⟩,⟨(68155479500200,68188087217072),(68197360379848,68229998579868)⟩⟩
private theorem minor300Cell23Weight41Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1298258593/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (10077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (10077/10000:ℚ))
  have h0 : (((1298258593/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (10077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight41Corner3 : MinorBoxPowers := ⟨⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(14792691624931,14800186473979),(14792691624931,14800186473979)⟩,⟨(10240006951684,10240321140659),(10240006951684,10240321140659)⟩,⟨(13185935941794,13199300870586),(13185935941794,13199300870586)⟩,⟨(101442317162163,101500910315783),(101507681795935,101566329009467)⟩⟩
private theorem minor300Cell23Weight41Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1298258593/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (10077/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (10077/10000:ℚ))
  have h0 : (((1298258593/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (10077/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight41 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1298258593/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight41Corner0Sound p hp) (minor300Cell23Weight41Corner1Sound p hp) (minor300Cell23Weight41Corner2Sound p hp) (minor300Cell23Weight41Corner3Sound p hp)

private theorem minor300Cell23Weight42First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (4433/10000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (4433/10000 : ℝ)
  have h2 : (⟨(4433/10000:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4433/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (161666256059/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54455098867407/10000000000000:ℚ), (54574621867729/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) (right:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54455098867407/10000000000000:ℚ), (6922869143503/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7433120995401/1250000000000:ℚ), (12139943330047/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(805705217669/10000000000000:ℚ), (161666256059/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) (right:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3296945750701/10000000000000:ℚ), (3310924924089/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56154043039119/10000000000000:ℚ), (28701385449767/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56154043039119/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight42Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4433/10000 : ℝ)^p+(173/100 : ℝ)^p) (4433/10000 : ℝ) := by
  let v0 : ℝ := (4433/10000 : ℝ)
  have h0 : (⟨(4433/10000:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4433/10000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(805705217669/10000000000000:ℚ), (161666256059/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) (right:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54455098867407/10000000000000:ℚ), (54574621867729/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) (right:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13815201021269/2500000000000:ℚ), (6922869143503/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30172399030451/5000000000000:ℚ), (12139943330047/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3296945750701/10000000000000:ℚ), (3310924924089/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(57033873136813/10000000000000:ℚ), (28701385449767/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (57033873136813/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight42Data : MinorBoxPowers := ⟨⟨(805705217669,808331280295),(805705217669,808331280295)⟩,⟨(805705217669,808331280295),(805705217669,808331280295)⟩,⟨(54455098867407,54574621867729),(54455098867407,54574621867729)⟩,⟨(1680975667627,1691951248257),(1680975667627,1691951248257)⟩,⟨(179996843343921,180126551246661),(180668955356739,180799315532947)⟩⟩

theorem minor300Cell23Weight42 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(93998941/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight42First p hp y hy)
  have boundY : minorWeight p (4433/10000 : ℝ) y (173/100 : ℝ)≤minorWeight p (4433/10000 : ℝ) (4433/10000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (4433/10000 : ℝ) y,minorWeight_swap p (4433/10000 : ℝ) (4433/10000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4433/10000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (4433/10000:ℚ)) (RatInterval.point_contains (4433/10000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor300Cell23Weight42Data.range (RatInterval.point (4433/10000:ℚ)) (RatInterval.point (4433/10000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((93998941/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight43First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (4433/10000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (4433/10000 : ℝ)
  have h2 : (⟨(4433/10000:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4433/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54455098867407/10000000000000:ℚ), (126548223795417/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) (right:=powerIntervalFromScaled (227/100:ℚ) (126133936688750,126548223795417)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54455098867407/10000000000000:ℚ), (126548223795419/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7433120995401/1250000000000:ℚ), (6934842663989/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(805705217669/10000000000000:ℚ), (161666256059/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) (right:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3296945750701/10000000000000:ℚ), (3310924924089/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56154043039119/10000000000000:ℚ), (135399907529079/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56154043039119/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight43Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4433/10000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (4433/10000 : ℝ)
  have h0 : (⟨(4433/10000:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4433/10000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(805705217669/10000000000000:ℚ), (161666256059/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) (right:=powerIntervalFromScaled (4433/10000:ℚ) (805705217669,808331280295)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(805705217669/10000000000000:ℚ), (808331280297/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(439915048847/5000000000000:ℚ), (442965541603/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54455098867407/10000000000000:ℚ), (54574621867729/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) (right:=powerIntervalFromScaled (173/100:ℚ) (54455098867407,54574621867729)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(222830264565429/10000000000000:ℚ), (111768825585109/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-55664455268131/2500000000000:ℚ), (-221944333482223/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-221944333482223/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight43Data : MinorBoxPowers := ⟨⟨(805705217669,808331280295),(805705217669,808331280295)⟩,⟨(54455098867407,54574621867729),(54455098867407,54574621867729)⟩,⟨(0,2),(0,2)⟩,⟨(7476171279528,7484111811934),(7476171279528,7484111811934)⟩,⟨(175681222248839,175806756931860),(176332773140135,176458936195775)⟩⟩

theorem minor300Cell23Weight43 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(426005223/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight43First p hp y hy)
  have boundY : minorWeight p (4433/10000 : ℝ) y (0 : ℝ)≤minorWeight p (4433/10000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (4433/10000 : ℝ) y,minorWeight_swap p (4433/10000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(4433/10000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (4433/10000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight43Data.range (RatInterval.point (4433/10000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((426005223/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight44Corner0 : MinorBoxPowers := ⟨⟨(3652495887426,3657251823729),(3652495887426,3657251823729)⟩,⟨(3652495887426,3657251823729),(3652495887426,3657251823729)⟩,⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(4901274336948,4914046603036),(4901274336948,4914046603036)⟩,⟨(140215666386031,140307973583042),(140626758978607,140719439480080)⟩⟩
private theorem minor300Cell23Weight44Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (39219561/1250000000 : ℝ)≤minorWeight p (7223/10000 : ℝ) (7223/10000 : ℝ) (15783/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7223/10000:ℚ))
    (RatInterval.point_contains (7223/10000:ℚ)) (RatInterval.point_contains (15783/10000:ℚ))
  have h0 : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight44Corner0.range
    (RatInterval.point (7223/10000:ℚ)) (RatInterval.point (7223/10000:ℚ))
    (RatInterval.point (15783/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight44Corner1 : MinorBoxPowers := ⟨⟨(3652495887426,3657251823729),(3652495887426,3657251823729)⟩,⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(11538321375509,11544370592034),(11538321375509,11544370592034)⟩,⟨(366308485996696,366637372355884),(367417498937852,367747658074982)⟩⟩
private theorem minor300Cell23Weight44Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (39219561/1250000000 : ℝ)≤minorWeight p (7223/10000 : ℝ) (15783/10000 : ℝ) (15783/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7223/10000:ℚ))
    (RatInterval.point_contains (15783/10000:ℚ)) (RatInterval.point_contains (15783/10000:ℚ))
  have h0 : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight44Corner1.range
    (RatInterval.point (7223/10000:ℚ)) (RatInterval.point (15783/10000:ℚ))
    (RatInterval.point (15783/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight44Corner2 : MinorBoxPowers := ⟨⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(3652495887426,3657251823729),(3652495887426,3657251823729)⟩,⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(11538321375509,11544370592034),(11538321375509,11544370592034)⟩,⟨(366308485996696,366637372355884),(367417498937852,367747658074982)⟩⟩
private theorem minor300Cell23Weight44Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (39219561/1250000000 : ℝ)≤minorWeight p (15783/10000 : ℝ) (7223/10000 : ℝ) (15783/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (15783/10000:ℚ))
    (RatInterval.point_contains (7223/10000:ℚ)) (RatInterval.point_contains (15783/10000:ℚ))
  have h0 : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight44Corner2.range
    (RatInterval.point (15783/10000:ℚ)) (RatInterval.point (7223/10000:ℚ))
    (RatInterval.point (15783/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight44Corner3 : MinorBoxPowers := ⟨⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(41001723137173,41076635758497),(41001723137173,41076635758497)⟩,⟨(27092307200005,27191396197003),(27092307200005,27191396197003)⟩,⟨(671968435435263,672673465780576),(674028095552359,674735801543494)⟩⟩
private theorem minor300Cell23Weight44Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (39219561/1250000000 : ℝ)≤minorWeight p (15783/10000 : ℝ) (15783/10000 : ℝ) (15783/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (15783/10000:ℚ))
    (RatInterval.point_contains (15783/10000:ℚ)) (RatInterval.point_contains (15783/10000:ℚ))
  have h0 : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight44Corner3.range
    (RatInterval.point (15783/10000:ℚ)) (RatInterval.point (15783/10000:ℚ))
    (RatInterval.point (15783/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight44 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (39219561/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight44Corner0Sound p hp) (minor300Cell23Weight44Corner1Sound p hp) (minor300Cell23Weight44Corner2Sound p hp) (minor300Cell23Weight44Corner3Sound p hp)

private def minor300Cell23Weight45Corner0 : MinorBoxPowers := ⟨⟨(2962039719130,2966699626747),(2962039719130,2966699626747)⟩,⟨(6046178909297,6050110661226),(6046178909297,6050110661226)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(5439808139744,5451909096984),(5439808139744,5451909096984)⟩,⟨(44658401469850,44675060225406),(44711183975103,44727875587396)⟩⟩
private theorem minor300Cell23Weight45Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (983052987/10000000000 : ℝ)≤minorWeight p (20251/30000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (20251/30000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((983052987/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight45Corner0.range
    (RatInterval.point (20251/30000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight45Corner1 : MinorBoxPowers := ⟨⟨(2962039719130,2966699626747),(2962039719130,2966699626747)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(7576441477789,7584119733299),(7576441477789,7584119733299)⟩,⟨(76947690407881,76986832618052),(77031324361469,77070529980782)⟩⟩
private theorem minor300Cell23Weight45Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (983052987/10000000000 : ℝ)≤minorWeight p (20251/30000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (20251/30000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((983052987/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight45Corner1.range
    (RatInterval.point (20251/30000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight45Corner2 : MinorBoxPowers := ⟨⟨(10772790495908,10773827945568),(10772790495908,10773827945568)⟩,⟨(6046178909297,6050110661226),(6046178909297,6050110661226)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(8592158947811,8596918410491),(8592158947811,8596918410491)⟩,⟨(71124308211091,71159092470846),(71174582775943,71209404163429)⟩⟩
private theorem minor300Cell23Weight45Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (983052987/10000000000 : ℝ)≤minorWeight p (30731/30000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (30731/30000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((983052987/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight45Corner2.range
    (RatInterval.point (30731/30000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight45Corner3 : MinorBoxPowers := ⟨⟨(10772790495908,10773827945568),(10772790495908,10773827945568)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(11959124299893,11966964231761),(11959124299893,11966964231761)⟩,⟨(109063905359900,109128871038435),(109144242556967,109209276131109)⟩⟩
private theorem minor300Cell23Weight45Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (983052987/10000000000 : ℝ)≤minorWeight p (30731/30000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (30731/30000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((983052987/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight45Corner3.range
    (RatInterval.point (30731/30000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight45 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (983052987/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight45Corner0Sound p hp) (minor300Cell23Weight45Corner1Sound p hp) (minor300Cell23Weight45Corner2Sound p hp) (minor300Cell23Weight45Corner3Sound p hp)

private def minor300Cell23Weight46Corner0 : MinorBoxPowers := ⟨⟨(6046178909297,6050110661226),(6046178909297,6050110661226)⟩,⟨(6046178909297,6050110661226),(6046178909297,6050110661226)⟩,⟨(10772790495908,10773827945568),(10772790495908,10773827945568)⟩,⟨(7003034811028,7012145738306),(7003034811028,7012145738306)⟩,⟨(40011578372117,40025407694086),(40037695829094,40051540691654)⟩⟩
private theorem minor300Cell23Weight46Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (621261669/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (30731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (30731/30000:ℚ))
  have h0 : (((621261669/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (30731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight46Corner1 : MinorBoxPowers := ⟨⟨(6046178909297,6050110661226),(6046178909297,6050110661226)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(10772790495908,10773827945568),(10772790495908,10773827945568)⟩,⟨(9753668153298,9754556050114),(9753668153298,9754556050114)⟩,⟨(71124308211091,71159092470846),(71174582775943,71209404163429)⟩⟩
private theorem minor300Cell23Weight46Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (621261669/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (30731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (30731/30000:ℚ))
  have h0 : (((621261669/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (30731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight46Corner2 : MinorBoxPowers := ⟨⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(6046178909297,6050110661226),(6046178909297,6050110661226)⟩,⟨(10772790495908,10773827945568),(10772790495908,10773827945568)⟩,⟨(9753668153298,9754556050114),(9753668153298,9754556050114)⟩,⟨(71124308211091,71159092470846),(71174582775943,71209404163429)⟩⟩
private theorem minor300Cell23Weight46Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (621261669/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (30731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (30731/30000:ℚ))
  have h0 : (((621261669/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (30731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight46Corner3 : MinorBoxPowers := ⟨⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(15405568251162,15414183107567),(15405568251162,15414183107567)⟩,⟨(10772790495908,10773827945568),(10772790495908,10773827945568)⟩,⟨(13569507435506,13584687926277),(13569507435506,13584687926277)⟩,⟨(109063905359900,109128871038435),(109144242556967,109209276131109)⟩⟩
private theorem minor300Cell23Weight46Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (621261669/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (30731/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (30731/30000:ℚ))
  have h0 : (((621261669/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (30731/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight46 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (621261669/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight46Corner0Sound p hp) (minor300Cell23Weight46Corner1Sound p hp) (minor300Cell23Weight46Corner2Sound p hp) (minor300Cell23Weight46Corner3Sound p hp)

private theorem minor300Cell23Weight47First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (14249/30000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (14249/30000 : ℝ)
  have h2 : (⟨(14249/30000:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14249/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (200111662037/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2063517024357/400000000000:ℚ), (51697537937541/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) (right:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2063517024357/400000000000:ℚ), (26349048123863/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28167007382473/5000000000000:ℚ), (14439278371877/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(997583037343/10000000000000:ℚ), (200111662037/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) (right:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4082109788807/10000000000000:ℚ), (2049143419259/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13058931981607/2500000000000:ℚ), (53675003698701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13058931981607/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight47Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((14249/30000 : ℝ)^p+(17/10 : ℝ)^p) (14249/30000 : ℝ) := by
  let v0 : ℝ := (14249/30000 : ℝ)
  have h0 : (⟨(14249/30000:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14249/30000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(997583037343/10000000000000:ℚ), (200111662037/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) (right:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2063517024357/400000000000:ℚ), (51697537937541/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) (right:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13146377161567/2500000000000:ℚ), (26349048123863/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14355843860431/2500000000000:ℚ), (14439278371877/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4082109788807/10000000000000:ℚ), (2049143419259/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(26662544301603/5000000000000:ℚ), (53675003698701/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (26662544301603/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight47Data : MinorBoxPowers := ⟨⟨(997583037343,1000558310185),(997583037343,1000558310185)⟩,⟨(997583037343,1000558310185),(997583037343,1000558310185)⟩,⟨(51587925608925,51697537937541),(51587925608925,51697537937541)⟩,⟨(1955444907958,1967126458102),(1955444907958,1967126458102)⟩,⟨(166831028642577,166948088626941),(167434712513586,167552346915238)⟩⟩

theorem minor300Cell23Weight47 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(117911307/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight47First p hp y hy)
  have boundY : minorWeight p (14249/30000 : ℝ) y (17/10 : ℝ)≤minorWeight p (14249/30000 : ℝ) (14249/30000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (14249/30000 : ℝ) y,minorWeight_swap p (14249/30000 : ℝ) (14249/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(14249/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (14249/30000:ℚ)) (RatInterval.point_contains (14249/30000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor300Cell23Weight47Data.range (RatInterval.point (14249/30000:ℚ)) (RatInterval.point (14249/30000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((117911307/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell23CertifiedGain6 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((7/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 6 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 6 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737178451/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737178451/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737178451/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737178451/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((110916557/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1419957067/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((110916557/625000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1419957067/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737178451/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737178451/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((110916557/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1419957067/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((110916557/625000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1419957067/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737178451/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737178451/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(179/100 : ℝ) := by norm_num
    have hPow : 0<(179/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(179/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(179/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1624261/250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(7183749/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((178920973/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(316531239/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((178920973/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(316531239/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((110916557/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1419957067/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((110916557/625000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1419957067/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737178451/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737178451/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(21751/30000:ℚ), (29231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737178451/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737178451/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(589836281/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((178920973/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(316531239/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(179/100 : ℝ) := by norm_num
    have hPow : 0<(179/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(179/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(179/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1624261/250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(7183749/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((178920973/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(316531239/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((178920973/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(316531239/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((178920973/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(316531239/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (11399/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(179/100 : ℝ) := by norm_num
    have hPow : 0<(179/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(179/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(179/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1624261/250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(7183749/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((436105723/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(436105723/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((436105723/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(436105723/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(24469/30000:ℚ), (44549/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(24469/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((436105723/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((436105723/10000000000:ℚ):ℚ):ℝ)≤(436105723/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain7 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((2/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 7 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 7 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347459831/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347459831/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347459831/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347459831/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1696379803/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1357319049/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1696379803/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1357319049/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347459831/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347459831/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1696379803/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1357319049/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1696379803/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1357319049/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347459831/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347459831/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(44/25 : ℝ) := by norm_num
    have hPow : 0<(44/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(44/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(44/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((8366899/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(37004953/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((416491647/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(46051273/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((416491647/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(46051273/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1696379803/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1357319049/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1696379803/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1357319049/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347459831/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347459831/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(21251/30000:ℚ), (29731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(21251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347459831/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347459831/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1112047777/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((416491647/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(46051273/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(44/25 : ℝ) := by norm_num
    have hPow : 0<(44/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(44/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(44/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((8366899/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(37004953/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((416491647/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(46051273/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((416491647/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(46051273/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((416491647/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(46051273/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (12349/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(44/25 : ℝ) := by norm_num
    have hPow : 0<(44/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(44/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(44/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((8366899/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(37004953/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23069/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((371108173/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(371108173/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23069/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((371108173/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(371108173/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(23069/30000:ℚ), (45949/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(23069/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((371108173/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((371108173/10000000000:ℚ):ℚ):ℝ)≤(371108173/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain8 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((3/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 8 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 8 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((163480809/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((163480809/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((163480809/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((163480809/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1622565939/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1298258593/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1622565939/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1298258593/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((163480809/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((163480809/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1622565939/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1298258593/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1622565939/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1298258593/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((163480809/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((163480809/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(173/100 : ℝ) := by norm_num
    have hPow : 0<(173/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(173/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(173/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((106266807/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(93998941/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((240801727/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(426005223/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((240801727/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(426005223/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1622565939/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1298258593/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1622565939/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1298258593/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((163480809/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((163480809/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(6917/10000:ℚ), (10077/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6917/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((163480809/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((163480809/1250000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(523221547/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((240801727/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(426005223/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(173/100 : ℝ) := by norm_num
    have hPow : 0<(173/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(173/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(173/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((106266807/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(93998941/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((240801727/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(426005223/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((240801727/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(426005223/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((240801727/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(426005223/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (4433/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(173/100 : ℝ) := by norm_num
    have hPow : 0<(173/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(173/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(173/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((106266807/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(93998941/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7223/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((39219561/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(39219561/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7223/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((39219561/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(39219561/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(7223/10000:ℚ), (15783/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(7223/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((39219561/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((39219561/1250000000:ℚ):ℚ):ℝ)≤(39219561/1250000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell23Weight48First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (14249/30000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (14249/30000 : ℝ)
  have h2 : (⟨(14249/30000:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14249/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2063517024357/400000000000:ℚ), (65899085019959/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) (right:=powerIntervalFromScaled (23/10:ℚ) (131359797102191,131798170039918)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2063517024357/400000000000:ℚ), (1647477125499/125000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28167007382473/5000000000000:ℚ), (144450794363753/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(997583037343/10000000000000:ℚ), (200111662037/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) (right:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4082109788807/10000000000000:ℚ), (2049143419259/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13058931981607/2500000000000:ℚ), (70184342287473/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13058931981607/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight48Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((14249/30000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (14249/30000 : ℝ)
  have h0 : (⟨(14249/30000:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14249/30000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(997583037343/10000000000000:ℚ), (200111662037/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) (right:=powerIntervalFromScaled (14249/30000:ℚ) (997583037343,1000558310185)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(997583037343/10000000000000:ℚ), (1000558310187/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(544680338389/5000000000000:ℚ), (219322381593/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2063517024357/400000000000:ℚ), (51697537937541/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) (right:=powerIntervalFromScaled (17/10:ℚ) (51587925608925,51697537937541)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(211097791591721/10000000000000:ℚ), (26469139424021/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-21066375471539/1000000000000:ℚ), (-52500294920939/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-52500294920939/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight48Data : MinorBoxPowers := ⟨⟨(997583037343,1000558310185),(997583037343,1000558310185)⟩,⟨(51587925608925,51697537937541),(51587925608925,51697537937541)⟩,⟨(0,2),(0,2)⟩,⟨(7910333799998,7917104220504),(7910333799998,7917104220504)⟩,⟨(161656459920442,161768618761258),(162237167415647,162349874244966)⟩⟩

theorem minor300Cell23Weight48 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(489748707/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight48First p hp y hy)
  have boundY : minorWeight p (14249/30000 : ℝ) y (0 : ℝ)≤minorWeight p (14249/30000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (14249/30000 : ℝ) y,minorWeight_swap p (14249/30000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(14249/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (14249/30000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight48Data.range (RatInterval.point (14249/30000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((489748707/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight49Corner0 : MinorBoxPowers := ⟨⟨(2970198445234,2974860616151),(2970198445234,2974860616151)⟩,⟨(2970198445234,2974860616151),(2970198445234,2974860616151)⟩,⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(4233764148374,4247065632251),(4233764148374,4247065632251)⟩,⟨(152599216182454,152702896659660),(153085657214508,153189789703840)⟩⟩
private theorem minor300Cell23Weight49Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263661223/10000000000 : ℝ)≤minorWeight p (20269/30000 : ℝ) (20269/30000 : ℝ) (48749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (20269/30000:ℚ))
    (RatInterval.point_contains (20269/30000:ℚ)) (RatInterval.point_contains (48749/30000:ℚ))
  have h0 : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight49Corner0.range
    (RatInterval.point (20269/30000:ℚ)) (RatInterval.point (20269/30000:ℚ))
    (RatInterval.point (48749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight49Corner1 : MinorBoxPowers := ⟨⟨(2970198445234,2974860616151),(2970198445234,2974860616151)⟩,⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(11073543928931,11077681004464),(11073543928931,11077681004464)⟩,⟨(418244880370274,418634230935871),(419600421266129,419991372424109)⟩⟩
private theorem minor300Cell23Weight49Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263661223/10000000000 : ℝ)≤minorWeight p (20269/30000 : ℝ) (48749/30000 : ℝ) (48749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (20269/30000:ℚ))
    (RatInterval.point_contains (48749/30000:ℚ)) (RatInterval.point_contains (48749/30000:ℚ))
  have h0 : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight49Corner1.range
    (RatInterval.point (20269/30000:ℚ)) (RatInterval.point (48749/30000:ℚ))
    (RatInterval.point (48749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight49Corner2 : MinorBoxPowers := ⟨⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(2970198445234,2974860616151),(2970198445234,2974860616151)⟩,⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(11073543928931,11077681004464),(11073543928931,11077681004464)⟩,⟨(418244880370274,418634230935871),(419600421266129,419991372424109)⟩⟩
private theorem minor300Cell23Weight49Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263661223/10000000000 : ℝ)≤minorWeight p (48749/30000 : ℝ) (20269/30000 : ℝ) (48749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (48749/30000:ℚ))
    (RatInterval.point_contains (20269/30000:ℚ)) (RatInterval.point_contains (48749/30000:ℚ))
  have h0 : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight49Corner2.range
    (RatInterval.point (48749/30000:ℚ)) (RatInterval.point (20269/30000:ℚ))
    (RatInterval.point (48749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight49Corner3 : MinorBoxPowers := ⟨⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(44867416150715,44954631050156),(44867416150715,44954631050156)⟩,⟨(28872493567053,28984849447436),(28872493567053,28984849447436)⟩,⟨(781541196480230,782390645054481),(784089918314290,784942774001598)⟩⟩
private theorem minor300Cell23Weight49Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (263661223/10000000000 : ℝ)≤minorWeight p (48749/30000 : ℝ) (48749/30000 : ℝ) (48749/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (48749/30000:ℚ))
    (RatInterval.point_contains (48749/30000:ℚ)) (RatInterval.point_contains (48749/30000:ℚ))
  have h0 : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight49Corner3.range
    (RatInterval.point (48749/30000:ℚ)) (RatInterval.point (48749/30000:ℚ))
    (RatInterval.point (48749/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight49 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (263661223/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight49Corner0Sound p hp) (minor300Cell23Weight49Corner1Sound p hp) (minor300Cell23Weight49Corner2Sound p hp) (minor300Cell23Weight49Corner3Sound p hp)

private def minor300Cell23Weight50Corner0 : MinorBoxPowers := ⟨⟨(2741425290322,2746012713442),(2741425290322,2746012713442)⟩,⟨(5721914026311,5726042698623),(5721914026311,5726042698623)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(5190499140949,5202936269313),(5190499140949,5202936269313)⟩,⟨(44919240875279,44936062152692),(44976171466752,44993028266345)⟩⟩
private theorem minor300Cell23Weight50Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (922024817/10000000000 : ℝ)≤minorWeight p (19751/30000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (19751/30000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((922024817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight50Corner0.range
    (RatInterval.point (19751/30000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight50Corner1 : MinorBoxPowers := ⟨⟨(2741425290322,2746012713442),(2741425290322,2746012713442)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(7477113283601,7485051374682),(7477113283601,7485051374682)⟩,⟨(80957890870265,81000098591461),(81052210112031,81094490539741)⟩⟩
private theorem minor300Cell23Weight50Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (922024817/10000000000 : ℝ)≤minorWeight p (19751/30000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (19751/30000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((922024817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight50Corner1.range
    (RatInterval.point (19751/30000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight50Corner2 : MinorBoxPowers := ⟨⟨(11324020667096,11325842341652),(11324020667096,11325842341652)⟩,⟨(5721914026311,5726042698623),(5721914026311,5726042698623)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(8576490635620,8581298582425),(8576490635620,8581298582425)⟩,⟨(74323291627862,74360455732497),(74382624242511,74419832815969)⟩⟩
private theorem minor300Cell23Weight50Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (922024817/10000000000 : ℝ)≤minorWeight p (31231/30000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (31231/30000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((922024817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight50Corner2.range
    (RatInterval.point (31231/30000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight50Corner3 : MinorBoxPowers := ⟨⟨(11324020667096,11325842341652),(11324020667096,11325842341652)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(12345233042688,12354764024980),(12345233042688,12354764024980)⟩,⟨(117143610072027,117215476306769),(117240567738703,117312517645081)⟩⟩
private theorem minor300Cell23Weight50Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (922024817/10000000000 : ℝ)≤minorWeight p (31231/30000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (31231/30000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((922024817/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight50Corner3.range
    (RatInterval.point (31231/30000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight50 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (922024817/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight50Corner0Sound p hp) (minor300Cell23Weight50Corner1Sound p hp) (minor300Cell23Weight50Corner2Sound p hp) (minor300Cell23Weight50Corner3Sound p hp)

private def minor300Cell23Weight51Corner0 : MinorBoxPowers := ⟨⟨(5721914026311,5726042698623),(5721914026311,5726042698623)⟩,⟨(5721914026311,5726042698623),(5721914026311,5726042698623)⟩,⟨(11324020667096,11325842341652),(11324020667096,11325842341652)⟩,⟨(6734986883437,6744709708946),(6734986883437,6744709708946)⟩,⟨(39726527568342,39740187554420),(39756017069001,39769694549876)⟩⟩
private theorem minor300Cell23Weight51Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1189902743/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (31231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (31231/30000:ℚ))
  have h0 : (((1189902743/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (31231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight51Corner1 : MinorBoxPowers := ⟨⟨(5721914026311,5726042698623),(5721914026311,5726042698623)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(11324020667096,11325842341652),(11324020667096,11325842341652)⟩,⟨(9702007171860,9703078428336),(9702007171860,9703078428336)⟩,⟨(74323291627862,74360455732497),(74382624242511,74419832815969)⟩⟩
private theorem minor300Cell23Weight51Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1189902743/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (31231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (31231/30000:ℚ))
  have h0 : (((1189902743/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (31231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight51Corner2 : MinorBoxPowers := ⟨⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(5721914026311,5726042698623),(5721914026311,5726042698623)⟩,⟨(11324020667096,11325842341652),(11324020667096,11325842341652)⟩,⟨(9702007171860,9703078428336),(9702007171860,9703078428336)⟩,⟨(74323291627862,74360455732497),(74382624242511,74419832815969)⟩⟩
private theorem minor300Cell23Weight51Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1189902743/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (31231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (31231/30000:ℚ))
  have h0 : (((1189902743/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (31231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight51Corner3 : MinorBoxPowers := ⟨⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(16035398649606,16045197416311),(16035398649606,16045197416311)⟩,⟨(11324020667096,11325842341652),(11324020667096,11325842341652)⟩,⟨(13959048654317,13976113805705),(13959048654317,13976113805705)⟩,⟨(117143610072027,117215476306769),(117240567738703,117312517645081)⟩⟩
private theorem minor300Cell23Weight51Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1189902743/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (31231/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (31231/30000:ℚ))
  have h0 : (((1189902743/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (31231/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight51 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1189902743/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight51Corner0Sound p hp) (minor300Cell23Weight51Corner1Sound p hp) (minor300Cell23Weight51Corner2Sound p hp) (minor300Cell23Weight51Corner3Sound p hp)

private theorem minor300Cell23Weight52First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (15199/30000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (15199/30000 : ℝ)
  have h2 : (⟨(15199/30000:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15199/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (61077761407/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48824671367291/10000000000000:ℚ), (48924927940137/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) (right:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48824671367291/10000000000000:ℚ), (50146483168277/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53316541133081/10000000000000:ℚ), (3435034097027/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(609118634887/5000000000000:ℚ), (61077761407/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) (right:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(997005381583/2000000000000:ℚ), (2501745107231/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48313050918619/10000000000000:ℚ), (49975518644517/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48313050918619/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight52Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((15199/30000 : ℝ)^p+(167/100 : ℝ)^p) (15199/30000 : ℝ) := by
  let v0 : ℝ := (15199/30000 : ℝ)
  have h0 : (⟨(15199/30000:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15199/30000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(609118634887/5000000000000:ℚ), (61077761407/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) (right:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(48824671367291/10000000000000:ℚ), (48924927940137/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) (right:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10008581727413/2000000000000:ℚ), (50146483168277/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(27323428115837/5000000000000:ℚ), (3435034097027/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(997005381583/2000000000000:ℚ), (2501745107231/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(12410841504303/2500000000000:ℚ), (49975518644517/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (12410841504303/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight52Data : MinorBoxPowers := ⟨⟨(1218237269774,1221555228140),(1218237269774,1221555228140)⟩,⟨(1218237269774,1221555228140),(1218237269774,1221555228140)⟩,⟨(48824671367291,48924927940137),(48824671367291,48924927940137)⟩,⟨(2252624081189,2264911163916),(2252624081189,2264911163916)⟩,⟨(154888882352484,154994693794242),(155430771958629,155537088970778)⟩⟩

theorem minor300Cell23Weight52 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(146228131/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight52First p hp y hy)
  have boundY : minorWeight p (15199/30000 : ℝ) y (167/100 : ℝ)≤minorWeight p (15199/30000 : ℝ) (15199/30000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (15199/30000 : ℝ) y,minorWeight_swap p (15199/30000 : ℝ) (15199/30000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(15199/30000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (15199/30000:ℚ)) (RatInterval.point_contains (15199/30000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor300Cell23Weight52Data.range (RatInterval.point (15199/30000:ℚ)) (RatInterval.point (15199/30000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((146228131/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight53First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (15199/30000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (15199/30000 : ℝ)
  have h2 : (⟨(15199/30000:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15199/30000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(48824671367291/10000000000000:ℚ), (34298406257431/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) (right:=powerIntervalFromScaled (233/100:ℚ) (136730218497861,137193625029724)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48824671367291/10000000000000:ℚ), (68596812514863/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53316541133081/10000000000000:ℚ), (7518210651629/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(609118634887/5000000000000:ℚ), (61077761407/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) (right:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(997005381583/2000000000000:ℚ), (2501745107231/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48313050918619/10000000000000:ℚ), (29075837224933/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48313050918619/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight53Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((15199/30000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (15199/30000 : ℝ)
  have h0 : (⟨(15199/30000:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15199/30000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(609118634887/5000000000000:ℚ), (61077761407/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) (right:=powerIntervalFromScaled (15199/30000:ℚ) (1218237269774,1221555228140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(609118634887/5000000000000:ℚ), (610777614071/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1330315098593/10000000000000:ℚ), (334706132511/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(48824671367291/10000000000000:ℚ), (48924927940137/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) (right:=powerIntervalFromScaled (167/100:ℚ) (48824671367291,48924927940137)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(99895277617477/5000000000000:ℚ), (100198252421401/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-199066189744209/10000000000000:ℚ), (-19845173070491/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-19845173070491/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight53Data : MinorBoxPowers := ⟨⟨(1218237269774,1221555228140),(1218237269774,1221555228140)⟩,⟨(48824671367291,48924927940137),(48824671367291,48924927940137)⟩,⟨(0,2),(0,2)⟩,⟨(8326099827474,8331668323234),(8326099827474,8331668323234)⟩,⟨(148767146874811,148867280132142),(149283737926288,149384347952698)⟩⟩

theorem minor300Cell23Weight53 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(280023799/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight53First p hp y hy)
  have boundY : minorWeight p (15199/30000 : ℝ) y (0 : ℝ)≤minorWeight p (15199/30000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (15199/30000 : ℝ) y,minorWeight_swap p (15199/30000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(15199/30000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (15199/30000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight53Data.range (RatInterval.point (15199/30000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((280023799/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight54Corner0 : MinorBoxPowers := ⟨⟨(2379858532307,2384276570958),(2379858532307,2384276570958)⟩,⟨(2379858532307,2384276570958),(2379858532307,2384276570958)⟩,⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(3619026510251,3632475914910),(3619026510251,3632475914910)⟩,⟨(167610065739311,167727867094921),(168183592485177,168301940215472)⟩⟩
private theorem minor300Cell23Weight54Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (8601271/400000000 : ℝ)≤minorWeight p (18869/30000 : ℝ) (18869/30000 : ℝ) (50149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18869/30000:ℚ))
    (RatInterval.point_contains (18869/30000:ℚ)) (RatInterval.point_contains (50149/30000:ℚ))
  have h0 : (((8601271/400000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight54Corner0.range
    (RatInterval.point (18869/30000:ℚ)) (RatInterval.point (18869/30000:ℚ))
    (RatInterval.point (50149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight54Corner1 : MinorBoxPowers := ⟨⟨(2379858532307,2384276570958),(2379858532307,2384276570958)⟩,⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(10562613007488,10564730988839),(10562613007488,10564730988839)⟩,⟨(477469810391797,477930068655251),(479114057699284,479576311829694)⟩⟩
private theorem minor300Cell23Weight54Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (8601271/400000000 : ℝ)≤minorWeight p (18869/30000 : ℝ) (50149/30000 : ℝ) (50149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18869/30000:ℚ))
    (RatInterval.point_contains (50149/30000:ℚ)) (RatInterval.point_contains (50149/30000:ℚ))
  have h0 : (((8601271/400000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight54Corner1.range
    (RatInterval.point (18869/30000:ℚ)) (RatInterval.point (50149/30000:ℚ))
    (RatInterval.point (50149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight54Corner2 : MinorBoxPowers := ⟨⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(2379858532307,2384276570958),(2379858532307,2384276570958)⟩,⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(10562613007488,10564730988839),(10562613007488,10564730988839)⟩,⟨(477469810391797,477930068655251),(479114057699284,479576311829694)⟩⟩
private theorem minor300Cell23Weight54Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (8601271/400000000 : ℝ)≤minorWeight p (50149/30000 : ℝ) (18869/30000 : ℝ) (50149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (50149/30000:ℚ))
    (RatInterval.point_contains (18869/30000:ℚ)) (RatInterval.point_contains (50149/30000:ℚ))
  have h0 : (((8601271/400000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight54Corner2.range
    (RatInterval.point (50149/30000:ℚ)) (RatInterval.point (18869/30000:ℚ))
    (RatInterval.point (50149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight54Corner3 : MinorBoxPowers := ⟨⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(48972473736984,49073225696074),(48972473736984,49073225696074)⟩,⟨(30714255554479,30840763545203),(30714255554479,30840763545203)⟩,⟨(905101477158943,906118368388946),(908225587216101,909246769246842)⟩⟩
private theorem minor300Cell23Weight54Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (8601271/400000000 : ℝ)≤minorWeight p (50149/30000 : ℝ) (50149/30000 : ℝ) (50149/30000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (50149/30000:ℚ))
    (RatInterval.point_contains (50149/30000:ℚ)) (RatInterval.point_contains (50149/30000:ℚ))
  have h0 : (((8601271/400000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight54Corner3.range
    (RatInterval.point (50149/30000:ℚ)) (RatInterval.point (50149/30000:ℚ))
    (RatInterval.point (50149/30000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight54 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (8601271/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight54Corner0Sound p hp) (minor300Cell23Weight54Corner1Sound p hp) (minor300Cell23Weight54Corner2Sound p hp) (minor300Cell23Weight54Corner3Sound p hp)

private def minor300Cell23Weight55Corner0 : MinorBoxPowers := ⟨⟨(2532211598229,2536709091968),(2532211598229,2536709091968)⟩,⟨(5409631558256,5413927448924),(5409631558256,5413927448924)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(4947387156265,4960110066184),(4947387156265,4960110066184)⟩,⟨(45305796682280,45322859506018),(45367019698471,45384120854140)⟩⟩
private theorem minor300Cell23Weight55Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (863463607/10000000000 : ℝ)≤minorWeight p (6417/10000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6417/10000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((863463607/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight55Corner0.range
    (RatInterval.point (6417/10000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight55Corner1 : MinorBoxPowers := ⟨⟨(2532211598229,2536709091968),(2532211598229,2536709091968)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(7372564743416,7380771136227),(7372564743416,7380771136227)⟩,⟨(85232113268833,85277642836915),(85338006130154,85383618686225)⟩⟩
private theorem minor300Cell23Weight55Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (863463607/10000000000 : ℝ)≤minorWeight p (6417/10000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6417/10000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((863463607/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight55Corner1.range
    (RatInterval.point (6417/10000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight55Corner2 : MinorBoxPowers := ⟨⟨(11894025450636,11896694614273),(11894025450636,11896694614273)⟩,⟨(5409631558256,5413927448924),(5409631558256,5413927448924)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(8555419061009,8560292047584),(8555419061009,8560292047584)⟩,⟨(77762695049758,77802456138079),(77831809717770,77871623386995)⟩⟩
private theorem minor300Cell23Weight55Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (863463607/10000000000 : ℝ)≤minorWeight p (10577/10000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (10577/10000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((863463607/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight55Corner2.range
    (RatInterval.point (10577/10000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight55Corner3 : MinorBoxPowers := ⟨⟨(11894025450636,11896694614273),(11894025450636,11896694614273)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(12737934364242,12749230844909),(12737934364242,12749230844909)⟩,⟨(125702204653791,125781531977673),(125817549914574,125896978808209)⟩⟩
private theorem minor300Cell23Weight55Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (863463607/10000000000 : ℝ)≤minorWeight p (10577/10000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (10577/10000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((863463607/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight55Corner3.range
    (RatInterval.point (10577/10000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight55 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (863463607/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight55Corner0Sound p hp) (minor300Cell23Weight55Corner1Sound p hp) (minor300Cell23Weight55Corner2Sound p hp) (minor300Cell23Weight55Corner3Sound p hp)

private def minor300Cell23Weight56Corner0 : MinorBoxPowers := ⟨⟨(5409631558256,5413927448924),(5409631558256,5413927448924)⟩,⟨(5409631558256,5413927448924),(5409631558256,5413927448924)⟩,⟨(11894025450636,11896694614273),(11894025450636,11896694614273)⟩,⟨(6472617817838,6482901955924),(6472617817838,6482901955924)⟩,⟨(39567047142147,39580612610337),(39599941907741,39613526858287)⟩⟩
private theorem minor300Cell23Weight56Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140184139/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (10577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (10577/10000:ℚ))
  have h0 : (((1140184139/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (10577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight56Corner1 : MinorBoxPowers := ⟨⟨(5409631558256,5413927448924),(5409631558256,5413927448924)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(11894025450636,11896694614273),(11894025450636,11896694614273)⟩,⟨(9645453734295,9646724567967),(9645453734295,9646724567967)⟩,⟨(77762695049758,77802456138079),(77831809717770,77871623386995)⟩⟩
private theorem minor300Cell23Weight56Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140184139/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (10577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (10577/10000:ℚ))
  have h0 : (((1140184139/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (10577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight56Corner2 : MinorBoxPowers := ⟨⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(5409631558256,5413927448924),(5409631558256,5413927448924)⟩,⟨(11894025450636,11896694614273),(11894025450636,11896694614273)⟩,⟨(9645453734295,9646724567967),(9645453734295,9646724567967)⟩,⟨(77762695049758,77802456138079),(77831809717770,77871623386995)⟩⟩
private theorem minor300Cell23Weight56Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140184139/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (10577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (10577/10000:ℚ))
  have h0 : (((1140184139/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (10577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight56Corner3 : MinorBoxPowers := ⟨⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(16682424444645,16693472830036),(16682424444645,16693472830036)⟩,⟨(11894025450636,11896694614273),(11894025450636,11896694614273)⟩,⟨(14354573850244,14373593553453),(14354573850244,14373593553453)⟩,⟨(125702204653791,125781531977673),(125817549914574,125896978808209)⟩⟩
private theorem minor300Cell23Weight56Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (1140184139/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (10577/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (10577/10000:ℚ))
  have h0 : (((1140184139/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (10577/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight56 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1140184139/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight56Corner0Sound p hp) (minor300Cell23Weight56Corner1Sound p hp) (minor300Cell23Weight56Corner2Sound p hp) (minor300Cell23Weight56Corner3Sound p hp)

private theorem minor300Cell23Weight57First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (5383/10000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (5383/10000 : ℝ)
  have h2 : (⟨(5383/10000:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5383/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1473422788029/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(46163335205937/10000000000000:ℚ), (11563693239419/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) (right:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46163335205937/10000000000000:ℚ), (9545639149141/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50410362044883/10000000000000:ℚ), (52310102537293/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(734888555717/5000000000000:ℚ), (1473422788029/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) (right:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6014327939987/10000000000000:ℚ), (6035139739767/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11093805576279/2500000000000:ℚ), (23147887298653/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11093805576279/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight57Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5383/10000 : ℝ)^p+(41/25 : ℝ)^p) (5383/10000 : ℝ) := by
  let v0 : ℝ := (5383/10000 : ℝ)
  have h0 : (⟨(5383/10000:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5383/10000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(734888555717/5000000000000:ℚ), (1473422788029/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) (right:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(46163335205937/10000000000000:ℚ), (11563693239419/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) (right:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47633112317371/10000000000000:ℚ), (9545639149141/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(52015358650569/10000000000000:ℚ), (52310102537293/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6014327939987/10000000000000:ℚ), (6035139739767/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(22990109455401/5000000000000:ℚ), (23147887298653/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (22990109455401/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell23Weight57Data : MinorBoxPowers := ⟨⟨(1469777111434,1473422788029),(1469777111434,1473422788029)⟩,⟨(1469777111434,1473422788029),(1469777111434,1473422788029)⟩,⟨(46163335205937,46254772957676),(46163335205937,46254772957676)⟩,⟨(2572796525448,2585575628743),(2572796525448,2585575628743)⟩,⟨(144111795094791,144207652239896),(144597931813256,144694233759200)⟩⟩

theorem minor300Cell23Weight57 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(89707287/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight57First p hp y hy)
  have boundY : minorWeight p (5383/10000 : ℝ) y (41/25 : ℝ)≤minorWeight p (5383/10000 : ℝ) (5383/10000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (5383/10000 : ℝ) y,minorWeight_swap p (5383/10000 : ℝ) (5383/10000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5383/10000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell23Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (5383/10000:ℚ)) (RatInterval.point_contains (5383/10000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor300Cell23Weight57Data.range (RatInterval.point (5383/10000:ℚ)) (RatInterval.point (5383/10000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((89707287/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell23Weight58First (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (5383/10000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (5383/10000 : ℝ)
  have h2 : (⟨(5383/10000:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5383/10000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(46163335205937/10000000000000:ℚ), (35684167549719/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) (right:=powerIntervalFromScaled (59/25:ℚ) (142247261152207,142736670198876)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46163335205937/10000000000000:ℚ), (71368335099439/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50410362044883/10000000000000:ℚ), (156439390537971/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(734888555717/5000000000000:ℚ), (1473422788029/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) (right:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6014327939987/10000000000000:ℚ), (6035139739767/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11093805576279/2500000000000:ℚ), (4700783206187/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11093805576279/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell23Weight58Second (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5383/10000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (5383/10000 : ℝ)
  have h0 : (⟨(5383/10000:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5383/10000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(273/250:ℚ), (137/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1023/250:ℚ), (512/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(734888555717/5000000000000:ℚ), (1473422788029/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) (right:=powerIntervalFromScaled (5383/10000:ℚ) (1469777111434,1473422788029)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(734888555717/5000000000000:ℚ), (1473422788031/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(320999321137/2000000000000:ℚ), (807435687841/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(46163335205937/10000000000000:ℚ), (11563693239419/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) (right:=powerIntervalFromScaled (41/25:ℚ) (46163335205937,46254772957676)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(94450183831347/5000000000000:ℚ), (189459550034641/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-46963638357239/2500000000000:ℚ), (-46821374071753/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-46821374071753/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell23Weight58Data : MinorBoxPowers := ⟨⟨(1469777111434,1473422788029),(1469777111434,1473422788029)⟩,⟨(46163335205937,46254772957676),(46163335205937,46254772957676)⟩,⟨(0,2),(0,2)⟩,⟨(8723114593513,8727464778960),(8723114593513,8727464778960)⟩,⟨(136953082661124,137042437909825),(137411737842800,137501506916708)⟩⟩

theorem minor300Cell23Weight58 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(637259463/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell23Weight58First p hp y hy)
  have boundY : minorWeight p (5383/10000 : ℝ) y (0 : ℝ)≤minorWeight p (5383/10000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (5383/10000 : ℝ) y,minorWeight_swap p (5383/10000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(5383/10000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell23Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell23Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (5383/10000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell23Weight58Data.range (RatInterval.point (5383/10000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((637259463/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell23Weight59Corner0 : MinorBoxPowers := ⟨⟨(1874538921339,1878598083804),(1874538921339,1878598083804)⟩,⟨(1874538921339,1878598083804),(1874538921339,1878598083804)⟩,⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(3056340693876,3069591542466),(3056340693876,3069591542466)⟩,⟨(185449821548422,185584839339468),(186124251822393,186259929149988)⟩⟩
private theorem minor300Cell23Weight59Corner0Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (164090081/10000000000 : ℝ)≤minorWeight p (5823/10000 : ℝ) (5823/10000 : ℝ) (17183/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (5823/10000:ℚ))
    (RatInterval.point_contains (5823/10000:ℚ)) (RatInterval.point_contains (17183/10000:ℚ))
  have h0 : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight59Corner0.range
    (RatInterval.point (5823/10000:ℚ)) (RatInterval.point (5823/10000:ℚ))
    (RatInterval.point (17183/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight59Corner1 : MinorBoxPowers := ⟨⟨(1874538921339,1878598083804),(1874538921339,1878598083804)⟩,⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(10006181863743,10006204514959),(10006181863743,10006204514959)⟩,⟨(544681300338398,545224242946669),(546662257688502,547207670027472)⟩⟩
private theorem minor300Cell23Weight59Corner1Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (164090081/10000000000 : ℝ)≤minorWeight p (5823/10000 : ℝ) (17183/10000 : ℝ) (17183/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (5823/10000:ℚ))
    (RatInterval.point_contains (17183/10000:ℚ)) (RatInterval.point_contains (17183/10000:ℚ))
  have h0 : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight59Corner1.range
    (RatInterval.point (5823/10000:ℚ)) (RatInterval.point (17183/10000:ℚ))
    (RatInterval.point (17183/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight59Corner2 : MinorBoxPowers := ⟨⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(1874538921339,1878598083804),(1874538921339,1878598083804)⟩,⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(10006181863743,10006204514959),(10006181863743,10006204514959)⟩,⟨(544681300338398,545224242946669),(546662257688502,547207670027472)⟩⟩
private theorem minor300Cell23Weight59Corner2Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (164090081/10000000000 : ℝ)≤minorWeight p (17183/10000 : ℝ) (5823/10000 : ℝ) (17183/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (17183/10000:ℚ))
    (RatInterval.point_contains (5823/10000:ℚ)) (RatInterval.point_contains (17183/10000:ℚ))
  have h0 : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight59Corner2.range
    (RatInterval.point (17183/10000:ℚ)) (RatInterval.point (5823/10000:ℚ))
    (RatInterval.point (17183/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell23Weight59Corner3 : MinorBoxPowers := ⟨⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(53324412260719,53440002936771),(53324412260719,53440002936771)⟩,⟨(32617914828478,32759479005637),(32617914828478,32759479005637)⟩,⟨(1043968457230561,1045178547472514),(1047765346164609,1048980786579529)⟩⟩
private theorem minor300Cell23Weight59Corner3Sound (p : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) :
    (164090081/10000000000 : ℝ)≤minorWeight p (17183/10000 : ℝ) (17183/10000 : ℝ) (17183/10000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell23Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (17183/10000:ℚ))
    (RatInterval.point_contains (17183/10000:ℚ)) (RatInterval.point_contains (17183/10000:ℚ))
  have h0 : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell23Weight59Corner3.range
    (RatInterval.point (17183/10000:ℚ)) (RatInterval.point (17183/10000:ℚ))
    (RatInterval.point (17183/10000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell23Weight59 (p x y z : ℝ) (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (164090081/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell23Weight59Corner0Sound p hp) (minor300Cell23Weight59Corner1Sound p hp) (minor300Cell23Weight59Corner2Sound p hp) (minor300Cell23Weight59Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell23CertifiedGain9 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 9 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 9 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((614310701/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((614310701/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((614310701/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((614310701/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388226979/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(621261669/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388226979/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(621261669/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((614310701/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((614310701/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388226979/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(621261669/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388226979/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(621261669/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((614310701/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((614310701/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(17/10 : ℝ) := by norm_num
    have hPow : 0<(17/10 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(17/10 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(17/10 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((16662499/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(117911307/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((553666143/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(489748707/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((553666143/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(489748707/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388226979/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(621261669/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388226979/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(621261669/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((614310701/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((614310701/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(20251/30000:ℚ), (30731/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20251/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((614310701/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((614310701/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(983052987/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((553666143/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(489748707/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(17/10 : ℝ) := by norm_num
    have hPow : 0<(17/10 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(17/10 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(17/10 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((16662499/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(117911307/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((553666143/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(489748707/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((553666143/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(489748707/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((553666143/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(489748707/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (14249/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(17/10 : ℝ) := by norm_num
    have hPow : 0<(17/10 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(17/10 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(17/10 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((16662499/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(117911307/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20269/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((263661223/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(263661223/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20269/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((263661223/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(263661223/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(20269/30000:ℚ), (48749/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(20269/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((263661223/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((263661223/10000000000:ℚ):ℚ):ℝ)≤(263661223/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain10 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((11/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 10 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 10 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((288087071/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((288087071/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((288087071/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((288087071/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1487142601/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1189902743/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1487142601/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1189902743/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((288087071/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((288087071/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1487142601/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1189902743/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1487142601/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1189902743/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((288087071/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((288087071/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(167/100 : ℝ) := by norm_num
    have hPow : 0<(167/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(167/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(167/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10332029/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(146228131/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((63313979/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(280023799/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((63313979/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(280023799/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1487142601/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1189902743/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1487142601/10000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1189902743/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((288087071/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((288087071/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(19751/30000:ℚ), (31231/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19751/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((288087071/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((288087071/2500000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(922024817/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((63313979/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(280023799/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(167/100 : ℝ) := by norm_num
    have hPow : 0<(167/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(167/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(167/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10332029/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(146228131/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((63313979/1000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(280023799/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((63313979/1000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(280023799/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((63313979/1000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(280023799/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (15199/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(167/100 : ℝ) := by norm_num
    have hPow : 0<(167/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(167/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(167/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10332029/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(146228131/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18869/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((8601271/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((8601271/400000000:ℚ):ℚ):ℝ)≤(8601271/400000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18869/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((8601271/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((8601271/400000000:ℚ):ℚ):ℝ)≤(8601271/400000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18869/30000:ℚ), (50149/30000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18869/30000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((8601271/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((8601271/400000000:ℚ):ℚ):ℝ)≤(8601271/400000000 : ℝ)).trans bound)

theorem moving300BernsteinCell23CertifiedGain11 {p t s : ℝ} {X : Triple}
    (hp : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11249009049/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11305106781/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell23CertifiedGain 11 r j:ℝ) else (moving300BernsteinCell23CertifiedGain 11 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((539579189/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((539579189/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((539579189/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((539579189/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((7125021/50000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1140184139/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((7125021/50000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1140184139/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((539579189/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((539579189/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((7125021/50000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1140184139/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((7125021/50000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1140184139/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((539579189/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((539579189/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(41/25 : ℝ) := by norm_num
    have hPow : 0<(41/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(41/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(41/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((50707523/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(89707287/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((180107157/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(637259463/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((180107157/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(637259463/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((7125021/50000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6249009049/5000000000 : ℝ)*(1140184139/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((7125021/50000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(1140184139/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((539579189/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((539579189/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(6417/10000:ℚ), (10577/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6417/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((539579189/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((539579189/5000000000:ℚ):ℚ):ℝ)≤(6249009049/5000000000 : ℝ)*(863463607/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((180107157/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(637259463/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(41/25 : ℝ) := by norm_num
    have hPow : 0<(41/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(41/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(41/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((50707523/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(89707287/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((180107157/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(637259463/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((180107157/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(637259463/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((180107157/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(637259463/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (5383/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(41/25 : ℝ) := by norm_num
    have hPow : 0<(41/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(41/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(41/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((50707523/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11305106781/10000000000 : ℝ)*(89707287/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5823/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((164090081/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(164090081/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5823/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((164090081/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(164090081/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5823/10000:ℚ), (17183/10000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5823/10000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell23Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((164090081/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((164090081/10000000000:ℚ):ℚ):ℝ)≤(164090081/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300Cell23Closed {p : ℝ} (hpI : (⟨(773/250:ℚ), (387/125:ℚ)⟩ : RatInterval).Contains p)
    (X : Triple) (hBox : ClosedCyclicBox (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) X)
    (hMean : averageOffDiagonal X=1) : 0≤tripleDeficit p (cyclicConstant p) X := by
  obtain ⟨t, ht, hMax, hLo, hHi⟩ := contact300Cell23 p hpI
  have hp₂ : 2<p := (show (2:ℝ)<(773/250 : ℝ) by norm_num).trans_le (by simpa using hpI.1)
  have hT : (⟨(8417/10000:ℚ), (8577/10000:ℚ)⟩ : RatInterval).Contains t := by
    constructor
    · simpa using ht.1.le
    · simpa using ht.2.le
  have hTL : (1/2:ℝ)≤t := (show (1/2:ℝ)≤(8417/10000 : ℝ) by norm_num).trans ht.1.le
  have hTU : t<2 := ht.2.trans (by norm_num)
  have tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X :=
    movingTube_of_uniform_box hT hBox (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tubeCast : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have controls := moving300BernsteinCell23CertifiedControls (X-cyclicContact t) (cyclicContact_off_mean hMean t)
  refine movingBernsteinDeficit_nonneg (by decide : 0<12) hp₂
    (by norm_num : (8417/10000 : ℝ)<(8577/10000 : ℝ)) ⟨ht.1.le,ht.2.le⟩ ⟨hTL,hTU.le⟩ hTU hMax X
    (fun i r j ↦ (moving300BernsteinCell23CertifiedGain i r j:ℝ)) (cyclicContact_off_mean hMean t) ?_ ?_
    (by simpa [Rat.cast_div] using controls.1)
    (by simpa [Rat.cast_div] using controls.2.1)
    (by simpa [Rat.cast_div] using controls.2.2)
  · intro s hs r
    exact movingTube_nonzero_along_path hT tubeCast hs
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) r
  intro i s hs r j
  fin_cases i
  · exact moving300BernsteinCell23CertifiedGain0 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(0:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain1 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(1:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain2 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(2:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain3 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(3:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain4 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(4:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain5 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(5:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain6 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(6:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain7 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(7:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain8 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(8:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain9 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(9:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain10 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(10:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell23CertifiedGain11 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(11:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

theorem solution {p : ℝ} (ha : (773/250:ℝ)≤p) (hb : p≤(387/125:ℝ)) (X : Triple)
    (box : ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X)
    (mean : averageOffDiagonal X = 1) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact moving300Cell23Closed ⟨by simpa using ha,by simpa using hb⟩ X box mean

#print axioms solution
