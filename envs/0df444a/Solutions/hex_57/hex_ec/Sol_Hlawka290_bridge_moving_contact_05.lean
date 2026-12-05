-- Prove2me | solution 1 for Hlawka290.bridge_moving_contact_05
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:10:32.878603+00:00
-- url     : https://prove2.me/submissions/8d6382bf-3b0b-43a0-837e-403358aeb9cd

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

theorem contact300Cell5LoSlope (p : ℝ) (hpI : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0<contactRatioSlopeNumerator p (538/625 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(538/625 : ℝ) := by norm_num
  let v0 : ℝ := (538/625 : ℝ)
  have h0 : (⟨(538/625:ℚ), (538/625:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (538/625:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/378:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(87/625:ℚ), (87/625:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6355422529263/10000000000000:ℚ), (3179617103757/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (538/625:ℚ) (6355422529263,6359234207514)) (right:=powerIntervalFromScaled (538/625:ℚ) (6355422529263,6359234207514)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26355422529263/10000000000000:ℚ), (13179617103757/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(3444423871351/2500000000000:ℚ), (3446051208957/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26355422529263/10000000000000:ℚ) (13777695485404,13783544782197)) (right:=powerIntervalFromScaled (13179617103757/5000000000000:ℚ) (13778354386193,13784204835828)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6431393111/2500000000000:ℚ), (6482320493/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87/625:ℚ) (25725572444,25929281972)) (right:=powerIntervalFromScaled (87/625:ℚ) (25725572444,25929281972)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(6431393111/1250000000000:ℚ), (6482320493/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(81116758383201/10000000000000:ℚ), (40670986931679/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(81168209528089/10000000000000:ℚ), (40696916213651/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(19985861449729/10000000000000:ℚ), (2002259502627/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81168209528089/10000000000000:ℚ) (19985861449729,20004199672317)) (right:=powerIntervalFromScaled (40696916213651/5000000000000:ℚ) (20004215618986,20022595026270)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(449394977503/312500000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(2396773213349/5000000000000:ℚ), (14987042449/31250000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(3444423871351/1250000000000:ℚ), (3446051208957/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(3766397972269/5000000000000:ℚ), (7582548221927/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(712/625:ℚ), (712/625:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(2730404044647/5000000000000:ℚ), (5463436402529/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(66514072663/80000000000:ℚ), (4161698373267/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(101/50:ℚ), (253/125:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(1845789535683/2500000000000:ℚ), (3693793103807/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (538/625:ℚ) (7383158142732,7387586207614)) (right:=powerIntervalFromScaled (538/625:ℚ) (7383158142732,7387586207614)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(19104544836253/10000000000000:ℚ), (19147346545701/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3444423871351/2500000000000:ℚ) (19104544836253,19129049961350)) (right:=powerIntervalFromScaled (3446051208957/2500000000000:ℚ) (19122781851736,19147346545701)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(963992337673/2500000000000:ℚ), (773385209743/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(577531709/31250000000:ℚ), (93136788689/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87/625:ℚ) (184810146880,186273577378)) (right:=powerIntervalFromScaled (87/625:ℚ) (184810146880,186273577378)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(577531709/15625000000:ℚ), (93136788689/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-93136788689/2500000000000:ℚ), (-577531709/15625000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(40500482967537/10000000000000:ℚ), (40764039682037/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19985861449729/10000000000000:ℚ) (40500482967537,40612815080422)) (right:=powerIntervalFromScaled (2002259502627/1000000000000:ℚ) (40650990703516,40764039682037)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-91985854849/10000000000000:ℚ), (-45336563383/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(864951577739/1000000000000:ℚ), (1732555926479/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(3257751868507/5000000000000:ℚ), (6568594429857/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(963992337673/1250000000000:ℚ), (773385209743/1000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(156052236563/200000000000:ℚ), (7825837952279/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(3243646813117/5000000000000:ℚ), (6513755415091/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(1748321923/10000000000000:ℚ), (81300803623/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Lo : (1748321923/10000000000000 : ℝ)≤v72 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Lo
  simp only [zero_sub] at h72Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Lo]

theorem contact300Cell5HiSlope (p : ℝ) (hpI : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : contactRatioSlopeNumerator p (548/625 : ℝ)<0 := by
  have hCap : 0≤(1:ℝ)-(548/625 : ℝ) := by norm_num
  let v0 : ℝ := (548/625 : ℝ)
  have h0 : (⟨(548/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (548/625:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/378:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(77/625:ℚ), (77/625:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6719411470611/10000000000000:ℚ), (3361473087557/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (548/625:ℚ) (6719411470611,6722946175114)) (right:=powerIntervalFromScaled (548/625:ℚ) (6719411470611,6722946175114)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26719411470611/10000000000000:ℚ), (13361473087557/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13840330394913/10000000000000:ℚ), (13846895970961/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26719411470611/10000000000000:ℚ) (13840330394913,13846289467232)) (right:=powerIntervalFromScaled (13361473087557/5000000000000:ℚ) (13840935835693,13846895970961)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(17783071737/10000000000000:ℚ), (4483161111/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77/625:ℚ) (17783071737,17932644444)) (right:=powerIntervalFromScaled (77/625:ℚ) (17783071737,17932644444)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(17783071737/5000000000000:ℚ), (4483161111/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(81116758383201/10000000000000:ℚ), (40670986931679/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(3246092981067/400000000000:ℚ), (40688919576123/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(19984567936653/10000000000000:ℚ), (20021292195909/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3246092981067/400000000000:ℚ) (19984567936653,20002903257588)) (right:=powerIntervalFromScaled (40688919576123/5000000000000:ℚ) (20002915706219,20021292195909)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(449394977503/312500000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(2396773213349/5000000000000:ℚ), (14987042449/31250000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13840330394913/5000000000000:ℚ), (13846895970961/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(7659368593917/10000000000000:ℚ), (7709224005269/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(702/625:ℚ), (702/625:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5384111346467/10000000000000:ℚ), (538670274519/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(8453627649723/10000000000000:ℚ), (4231392312247/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(101/50:ℚ), (253/125:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(7663562352431/10000000000000:ℚ), (7667593721617/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (548/625:ℚ) (7663562352431,7667593721617)) (right:=powerIntervalFromScaled (548/625:ℚ) (7663562352431,7667593721617)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(19280391333019/10000000000000:ℚ), (9662006415857/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13840330394913/10000000000000:ℚ) (19280391333019,19305472274293)) (right:=powerIntervalFromScaled (13846895970961/10000000000000:ℚ) (19298871191901,19324012831714)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(3965823464913/10000000000000:ℚ), (795377395529/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(144343114759/10000000000000:ℚ), (145557178917/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77/625:ℚ) (144343114759,145557178917)) (right:=powerIntervalFromScaled (77/625:ℚ) (144343114759,145557178917)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(144343114759/5000000000000:ℚ), (145557178917/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-145557178917/5000000000000:ℚ), (-144343114759/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(40495188220851/10000000000000:ℚ), (40758671332783/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19984567936653/10000000000000:ℚ) (40495188220851,40607495135192)) (right:=powerIntervalFromScaled (20021292195909/10000000000000:ℚ) (40645647821318,40758671332783)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-71888629397/10000000000000:ℚ), (-4426760921/625000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(8759369891611/10000000000000:ℚ), (350909622453/400000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(670912426503/1000000000000:ℚ), (6763102212737/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(3965823464913/5000000000000:ℚ), (795377395529/1000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(4001237552281/5000000000000:ℚ), (8025662584687/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(3382497240507/5000000000000:ℚ), (6791945392307/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(-82821127277/10000000000000:ℚ), (-1892268277/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Hi : v72≤(-1892268277/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Hi
  simp only [zero_sub] at h72Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Hi]

theorem contact300Cell5MidLower : (11000560839/10000000000 : ℝ)≤(contactRatioNumerator (151/50 : ℝ) (543/625 : ℝ))/(contactRatioGap (151/50 : ℝ) (543/625 : ℝ)) := by
  have hCap : 0≤(1:ℝ)-(543/625 : ℝ) := by norm_num
  let v0 : ℝ := (151/50 : ℝ)
  have h0 : (⟨(151/50:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (151/50:ℚ)
  let v2 : ℝ := (543/625 : ℝ)
  have h2 : (⟨(543/625:ℚ), (543/625:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (543/625:ℚ)
  let v4 : ℝ := (0 : ℝ)
  have h4 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v6 : ℝ := (1 : ℝ)
  have h6 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v8 : ℝ := (2 : ℝ)
  have h8 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v10 : ℝ := (3 : ℝ)
  have h10 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v6 - v2
  have h14 : (⟨(82/625:ℚ), (82/625:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h2) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ v0
  have h16 : (⟨(653939894617/1000000000000:ℚ), (6539398946173/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (543/625:ℚ) (6539398946170,6539398946173)) (right:=powerIntervalFromScaled (543/625:ℚ) (6539398946170,6539398946173)) h2 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 + v8
  have h18 : (⟨(2653939894617/1000000000000:ℚ), (26539398946173/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h8) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v18 ^ v12
  have h20 : (⟨(552613228727/400000000000:ℚ), (13815330718179/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2653939894617/1000000000000:ℚ) (13815330718175,13815330718178)) (right:=powerIntervalFromScaled (26539398946173/10000000000000:ℚ) (13815330718176,13815330718179)) h18 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(10842518857/5000000000000:ℚ), (21685037717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82/625:ℚ) (21685037714,21685037717)) (right:=powerIntervalFromScaled (82/625:ℚ) (21685037714,21685037717)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v8 * v22
  have h24 : (⟨(10842518857/2500000000000:ℚ), (21685037717/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ v0
  have h26 : (⟨(81116758383201/10000000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v24 + v26
  have h28 : (⟨(81160128458629/10000000000000:ℚ), (40580064229319/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h26) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 ^ v12
  have h30 : (⟨(4000708035443/2000000000000:ℚ), (20003540177219/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81160128458629/10000000000000:ℚ) (20003540177215,20003540177218)) (right:=powerIntervalFromScaled (40580064229319/5000000000000:ℚ) (20003540177216,20003540177219)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v10 ^ v12
  have h32 : (⟨(14387560751037/10000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) h10 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v10
  have h34 : (⟨(4795853583679/10000000000000:ℚ), (14987042449/31250000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h10 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v8 * v20
  have h36 : (⟨(552613228727/200000000000:ℚ), (13815330718179/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h20) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 - v30
  have h38 : (⟨(7627121259131/10000000000000:ℚ), (7627121259143/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v8 - v2
  have h40 : (⟨(707/625:ℚ), (707/625:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h8 h2) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v34 * v40
  have h42 : (⟨(5425069573857/10000000000000:ℚ), (5425069573859/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v20 - v42
  have h44 : (⟨(2097565286079/2500000000000:ℚ), (4195130572161/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v38
  have h46 : (⟨(2750140209931/2500000000000:ℚ), (44002243359/40000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h46Lo : (2750140209931/2500000000000 : ℝ)≤v46 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46] at h46Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h46Lo]

theorem contact300Cell5MidUpper (p : ℝ) (hpI : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : (contactRatioNumerator p (543/625 : ℝ))/(contactRatioGap p (543/625 : ℝ))≤(55247643/50000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(543/625 : ℝ) := by norm_num
  let v0 : ℝ := (543/625 : ℝ)
  have h0 : (⟨(543/625:ℚ), (543/625:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (543/625:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/378:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(82/625:ℚ), (82/625:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1633930278893/2500000000000:ℚ), (6539398946173/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (543/625:ℚ) (6535721115572,6539398946173)) (right:=powerIntervalFromScaled (543/625:ℚ) (6535721115572,6539398946173)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(6633930278893/2500000000000:ℚ), (26539398946173/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13808792986887/10000000000000:ℚ), (13815330718179/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6633930278893/2500000000000:ℚ) (13808792986887,13814696738831)) (right:=powerIntervalFromScaled (26539398946173/10000000000000:ℚ) (13809425857045,13815330718179)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(4301915869/2000000000000:ℚ), (21685037717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82/625:ℚ) (21509579345,21685037717)) (right:=powerIntervalFromScaled (82/625:ℚ) (21509579345,21685037717)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(4301915869/1000000000000:ℚ), (21685037717/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(81116758383201/10000000000000:ℚ), (40670986931679/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(81159777541891/10000000000000:ℚ), (10173167992349/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(1249073428473/625000000000:ℚ), (10010951782837/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81159777541891/10000000000000:ℚ) (19985174855568,20003511537951)) (right:=powerIntervalFromScaled (10173167992349/1250000000000:ℚ) (20003525706880,20021903565674)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(449394977503/312500000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(2396773213349/5000000000000:ℚ), (14987042449/31250000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13808792986887/5000000000000:ℚ), (13815330718179/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(75956824081/100000000000:ℚ), (764548658079/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(707/625:ℚ), (707/625:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(135561492947/250000000000:ℚ), (5425069573859/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(2095930853257/2500000000000:ℚ), (8392871000299/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 / v36
  have h44 : (⟨(548279257601/500000000000:ℚ), (138119107497/125000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h42 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h44Hi : v44≤(138119107497/125000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44] at h44Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h44Hi]

theorem contact300Cell5Rate (p : ℝ) (hpI : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (t : ℝ) (htI : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t) : |contactRatioRate p t|≤(33657949/500000000 : ℝ) := by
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
  have h8 : (⟨(125/378:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(77/625:ℚ), (87/625:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := t ^ p
  have h12 : (⟨(6355422529263/10000000000000:ℚ), (3361473087557/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (538/625:ℚ) (6355422529263,6359234207514)) (right:=powerIntervalFromScaled (548/625:ℚ) (6719411470611,6722946175114)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v12 + v4
  have h14 : (⟨(26355422529263/10000000000000:ℚ), (13361473087557/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h4) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(3444423871351/2500000000000:ℚ), (13846895970961/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26355422529263/10000000000000:ℚ) (13777695485404,13783544782197)) (right:=powerIntervalFromScaled (13361473087557/5000000000000:ℚ) (13840935835693,13846895970961)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v10 ^ p
  have h18 : (⟨(17783071737/10000000000000:ℚ), (6482320493/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77/625:ℚ) (17783071737,17932644444)) (right:=powerIntervalFromScaled (87/625:ℚ) (25725572444,25929281972)) h10 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(17783071737/5000000000000:ℚ), (6482320493/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(81116758383201/10000000000000:ℚ), (40670986931679/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81341973863358)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v20 + v22
  have h24 : (⟨(3246092981067/400000000000:ℚ), (40696916213651/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h20 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 ^ v8
  have h26 : (⟨(19984567936653/10000000000000:ℚ), (2002259502627/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3246092981067/400000000000:ℚ) (19984567936653,20002903257588)) (right:=powerIntervalFromScaled (40696916213651/5000000000000:ℚ) (20004215618986,20022595026270)) h24 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v6 ^ v8
  have h28 : (⟨(449394977503/312500000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14380639280096,14387560751040)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 / v6
  have h30 : (⟨(2396773213349/5000000000000:ℚ), (14987042449/31250000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h28 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v16
  have h32 : (⟨(3444423871351/1250000000000:ℚ), (13846895970961/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h16) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v26
  have h34 : (⟨(3766397972269/5000000000000:ℚ), (7709224005269/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v4 - t
  have h36 : (⟨(702/625:ℚ), (712/625:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 * v36
  have h38 : (⟨(5384111346467/10000000000000:ℚ), (5463436402529/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h36) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v16 - v38
  have h40 : (⟨(66514072663/80000000000:ℚ), (4231392312247/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := p - v2
  have h42 : (⟨(101/50:ℚ), (253/125:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t ^ v42
  have h44 : (⟨(1845789535683/2500000000000:ℚ), (7667593721617/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (538/625:ℚ) (7383158142732,7387586207614)) (right:=powerIntervalFromScaled (548/625:ℚ) (7663562352431,7667593721617)) htI h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v16 ^ v42
  have h46 : (⟨(19104544836253/10000000000000:ℚ), (9662006415857/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3444423871351/2500000000000:ℚ) (19104544836253,19129049961350)) (right:=powerIntervalFromScaled (13846895970961/10000000000000:ℚ) (19298871191901,19324012831714)) h16 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v46
  have h48 : (⟨(3820716849563/10000000000000:ℚ), (2006745983047/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h46 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v10 ^ v42
  have h50 : (⟨(144343114759/10000000000000:ℚ), (93136788689/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77/625:ℚ) (144343114759,145557178917)) (right:=powerIntervalFromScaled (87/625:ℚ) (184810146880,186273577378)) h10 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 * v50
  have h52 : (⟨(144343114759/5000000000000:ℚ), (93136788689/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h50) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v0 - v52
  have h54 : (⟨(-93136788689/2500000000000:ℚ), (-144343114759/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v26 ^ v42
  have h56 : (⟨(40495188220851/10000000000000:ℚ), (40764039682037/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19984567936653/10000000000000:ℚ) (40495188220851,40607495135192)) (right:=powerIntervalFromScaled (2002259502627/1000000000000:ℚ) (40650990703516,40764039682037)) h26 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v54 / v56
  have h58 : (⟨(-45998941001/5000000000000:ℚ), (-70818847143/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h56 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v48 + v30
  have h60 : (⟨(8614263276261/10000000000000:ℚ), (4404672774887/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_add h48 h30) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v60 * v34
  have h62 : (⟨(324447437363/500000000000:ℚ), (6791321818303/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h34) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v4 * v48
  have h64 : (⟨(3820716849563/5000000000000:ℚ), (2006745983047/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h48) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v64 - v58
  have h66 : (⟨(7712252546269/10000000000000:ℚ), (811898181419/1000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h58) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v40 * v66
  have h68 : (⟨(400760411139/625000000000:ℚ), (214716232699/312500000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h40 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v62 - v68
  have h70 : (⟨(-95492674777/2500000000000:ℚ), (379155240079/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h62 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v34
  have h72 : (⟨(1418575368551/2500000000000:ℚ), (2971606738171/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h34) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-134631795947/2000000000000:ℚ), (334098603857/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h74Lo : (-134631795947/2000000000000 : ℝ)≤v74 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.1
  have h74Hi : v74≤(334098603857/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72,v74] at h74Lo h74Hi
  simp only [zero_sub] at h74Lo h74Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  apply abs_le.mpr
  exact ⟨by nlinarith only [h74Lo],by nlinarith only [h74Hi]⟩

theorem contact300Cell5 (p : ℝ) (hpI : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    ∃ t∈Ioo (538/625 : ℝ) (548/625 : ℝ), IsLocalMax (cyclicRatio p) t ∧
      (11000560839/10000000000 : ℝ)≤cyclicRatio p t ∧ cyclicRatio p t≤(690932117/625000000 : ℝ) := by
  have hp0 : (151/50 : ℝ)≤p := by simpa using hpI.1
  have hp : 1<p := by linarith only [hp0]
  have hLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p (((538/625 : ℝ)+(548/625 : ℝ))/2) := by
    have a := contact300Cell5MidLower
    have b := cyclicRatio_monotone_exponent (by norm_num : 1<(151/50 : ℝ)) hp0
      (show (543/625 : ℝ)∈Icc (1/2:ℝ) 2 by constructor <;> norm_num)
    have midpoint : ((538/625 : ℝ)+(548/625 : ℝ))/2=(543/625 : ℝ) := by norm_num
    rw [midpoint]
    rw [contactRatio_eq (by norm_num : 1<(151/50 : ℝ)) (by norm_num : 0≤(543/625 : ℝ)) (by norm_num : (543/625 : ℝ)≤2)] at b
    exact a.trans b
  have hU : cyclicRatio p (((538/625 : ℝ)+(548/625 : ℝ))/2)≤(55247643/50000000 : ℝ) := by
    have midpoint : ((538/625 : ℝ)+(548/625 : ℝ))/2=(543/625 : ℝ) := by norm_num
    rw [midpoint,contactRatio_eq hp (by norm_num : 0≤(543/625 : ℝ)) (by norm_num : (543/625 : ℝ)≤2)]
    exact contact300Cell5MidUpper p hpI
  refine contact_of_certified_scalar_bounds (speed := (33657949/500000000 : ℝ)) hp (by norm_num) (by norm_num) (by norm_num)
    (contact300Cell5LoSlope p hpI) (contact300Cell5HiSlope p hpI) hLo hU ?_ (by norm_num)
  intro s hs
  apply contact300Cell5Rate p hpI s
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

def moving300BernsteinCell5CertifiedGain : Fin 12 → Fin 7 → Fin 3 → ℚ := ![![![(1942377963/10000000000:ℚ),(1942377963/10000000000:ℚ),(442617929/2000000000:ℚ)],![(1942377963/10000000000:ℚ),(442617929/2000000000:ℚ),(1942377963/10000000000:ℚ)],![(2461007/2500000000:ℚ),(29822011/2500000000:ℚ),(29822011/2500000000:ℚ)],![(442617929/2000000000:ℚ),(1942377963/10000000000:ℚ),(1942377963/10000000000:ℚ)],![(29822011/2500000000:ℚ),(2461007/2500000000:ℚ),(29822011/2500000000:ℚ)],![(29822011/2500000000:ℚ),(29822011/2500000000:ℚ),(2461007/2500000000:ℚ)],![(119604033/1250000000:ℚ),(119604033/1250000000:ℚ),(119604033/1250000000:ℚ)]],![![(232118039/1250000000:ℚ),(232118039/1250000000:ℚ),(2107259203/10000000000:ℚ)],![(232118039/1250000000:ℚ),(2107259203/10000000000:ℚ),(232118039/1250000000:ℚ)],![(3755457/2500000000:ℚ),(75402617/5000000000:ℚ),(75402617/5000000000:ℚ)],![(2107259203/10000000000:ℚ),(232118039/1250000000:ℚ),(232118039/1250000000:ℚ)],![(75402617/5000000000:ℚ),(3755457/2500000000:ℚ),(75402617/5000000000:ℚ)],![(75402617/5000000000:ℚ),(75402617/5000000000:ℚ),(3755457/2500000000:ℚ)],![(212987091/2500000000:ℚ),(212987091/2500000000:ℚ),(212987091/2500000000:ℚ)]],![![(1776384393/10000000000:ℚ),(1776384393/10000000000:ℚ),(502001967/2500000000:ℚ)],![(1776384393/10000000000:ℚ),(502001967/2500000000:ℚ),(1776384393/10000000000:ℚ)],![(21805259/10000000000:ℚ),(37199321/2000000000:ℚ),(37199321/2000000000:ℚ)],![(502001967/2500000000:ℚ),(1776384393/10000000000:ℚ),(1776384393/10000000000:ℚ)],![(37199321/2000000000:ℚ),(21805259/10000000000:ℚ),(37199321/2000000000:ℚ)],![(37199321/2000000000:ℚ),(37199321/2000000000:ℚ),(21805259/10000000000:ℚ)],![(152368369/2000000000:ℚ),(152368369/2000000000:ℚ),(152368369/2000000000:ℚ)]],![![(1700359791/10000000000:ℚ),(1700359791/10000000000:ℚ),(478709147/2500000000:ℚ)],![(1700359791/10000000000:ℚ),(478709147/2500000000:ℚ),(1700359791/10000000000:ℚ)],![(30493207/10000000000:ℚ),(56309261/2500000000:ℚ),(56309261/2500000000:ℚ)],![(478709147/2500000000:ℚ),(1700359791/10000000000:ℚ),(1700359791/10000000000:ℚ)],![(56309261/2500000000:ℚ),(30493207/10000000000:ℚ),(56309261/2500000000:ℚ)],![(56309261/2500000000:ℚ),(56309261/2500000000:ℚ),(30493207/10000000000:ℚ)],![(17100001/250000000:ℚ),(17100001/250000000:ℚ),(17100001/250000000:ℚ)]],![![(814177677/5000000000:ℚ),(814177677/5000000000:ℚ),(1827290691/10000000000:ℚ)],![(814177677/5000000000:ℚ),(1827290691/10000000000:ℚ),(814177677/5000000000:ℚ)],![(10356187/2500000000:ℚ),(430293/16000000:ℚ),(430293/16000000:ℚ)],![(1827290691/10000000000:ℚ),(814177677/5000000000:ℚ),(814177677/5000000000:ℚ)],![(430293/16000000:ℚ),(10356187/2500000000:ℚ),(430293/16000000:ℚ)],![(430293/16000000:ℚ),(430293/16000000:ℚ),(10356187/2500000000:ℚ)],![(154101479/2500000000:ℚ),(154101479/2500000000:ℚ),(154101479/2500000000:ℚ)]],![![(1554105711/10000000000:ℚ),(1554105711/10000000000:ℚ),(1704058/9765625:ℚ)],![(1554105711/10000000000:ℚ),(1704058/9765625:ℚ),(1554105711/10000000000:ℚ)],![(27490149/5000000000:ℚ),(317513741/10000000000:ℚ),(317513741/10000000000:ℚ)],![(1704058/9765625:ℚ),(1554105711/10000000000:ℚ),(1554105711/10000000000:ℚ)],![(317513741/10000000000:ℚ),(27490149/5000000000:ℚ),(317513741/10000000000:ℚ)],![(317513741/10000000000:ℚ),(317513741/10000000000:ℚ),(27490149/5000000000:ℚ)],![(547036617/10000000000:ℚ),(547036617/10000000000:ℚ),(547036617/10000000000:ℚ)]],![![(147421669/1000000000:ℚ),(147421669/1000000000:ℚ),(166745179/1000000000:ℚ)],![(147421669/1000000000:ℚ),(166745179/1000000000:ℚ),(147421669/1000000000:ℚ)],![(71580867/10000000000:ℚ),(185713867/5000000000:ℚ),(185713867/5000000000:ℚ)],![(166745179/1000000000:ℚ),(147421669/1000000000:ℚ),(147421669/1000000000:ℚ)],![(185713867/5000000000:ℚ),(71580867/10000000000:ℚ),(185713867/5000000000:ℚ)],![(185713867/5000000000:ℚ),(185713867/5000000000:ℚ),(71580867/10000000000:ℚ)],![(470410097/10000000000:ℚ),(470410097/10000000000:ℚ),(470410097/10000000000:ℚ)]],![![(1395898631/10000000000:ℚ),(1395898631/10000000000:ℚ),(1594404577/10000000000:ℚ)],![(1395898631/10000000000:ℚ),(1594404577/10000000000:ℚ),(1395898631/10000000000:ℚ)],![(11460569/1250000000:ℚ),(26946103/625000000:ℚ),(26946103/625000000:ℚ)],![(1594404577/10000000000:ℚ),(1395898631/10000000000:ℚ),(1395898631/10000000000:ℚ)],![(26946103/625000000:ℚ),(11460569/1250000000:ℚ),(26946103/625000000:ℚ)],![(26946103/625000000:ℚ),(26946103/625000000:ℚ),(11460569/1250000000:ℚ)],![(401689611/10000000000:ℚ),(401689611/10000000000:ℚ),(401689611/10000000000:ℚ)]],![![(1319466961/10000000000:ℚ),(1319466961/10000000000:ℚ),(305101999/2000000000:ℚ)],![(1319466961/10000000000:ℚ),(305101999/2000000000:ℚ),(1319466961/10000000000:ℚ)],![(115779233/10000000000:ℚ),(248554699/5000000000:ℚ),(248554699/5000000000:ℚ)],![(305101999/2000000000:ℚ),(1319466961/10000000000:ℚ),(1319466961/10000000000:ℚ)],![(248554699/5000000000:ℚ),(115779233/10000000000:ℚ),(248554699/5000000000:ℚ)],![(248554699/5000000000:ℚ),(248554699/5000000000:ℚ),(115779233/10000000000:ℚ)],![(340835321/10000000000:ℚ),(340835321/10000000000:ℚ),(340835321/10000000000:ℚ)]],![![(311295371/2500000000:ℚ),(311295371/2500000000:ℚ),(1460496123/10000000000:ℚ)],![(311295371/2500000000:ℚ),(1460496123/10000000000:ℚ),(311295371/2500000000:ℚ)],![(72185159/5000000000:ℚ),(569797879/10000000000:ℚ),(569797879/10000000000:ℚ)],![(1460496123/10000000000:ℚ),(311295371/2500000000:ℚ),(311295371/2500000000:ℚ)],![(569797879/10000000000:ℚ),(72185159/5000000000:ℚ),(569797879/10000000000:ℚ)],![(569797879/10000000000:ℚ),(569797879/10000000000:ℚ),(72185159/5000000000:ℚ)],![(71869359/2500000000:ℚ),(71869359/2500000000:ℚ),(71869359/2500000000:ℚ)]],![![(293312543/2500000000:ℚ),(293312543/2500000000:ℚ),(1399095529/10000000000:ℚ)],![(293312543/2500000000:ℚ),(1399095529/10000000000:ℚ),(293312543/2500000000:ℚ)],![(177962291/10000000000:ℚ),(324813821/5000000000:ℚ),(324813821/5000000000:ℚ)],![(1399095529/10000000000:ℚ),(293312543/2500000000:ℚ),(293312543/2500000000:ℚ)],![(324813821/5000000000:ℚ),(177962291/10000000000:ℚ),(324813821/5000000000:ℚ)],![(324813821/5000000000:ℚ),(324813821/5000000000:ℚ),(177962291/10000000000:ℚ)],![(60262707/2500000000:ℚ),(60262707/2500000000:ℚ),(60262707/2500000000:ℚ)]],![![(1103833429/10000000000:ℚ),(1103833429/10000000000:ℚ),(83816403/625000000:ℚ)],![(1103833429/10000000000:ℚ),(83816403/625000000:ℚ),(1103833429/10000000000:ℚ)],![(217032949/10000000000:ℚ),(736967701/10000000000:ℚ),(736967701/10000000000:ℚ)],![(83816403/625000000:ℚ),(1103833429/10000000000:ℚ),(1103833429/10000000000:ℚ)],![(736967701/10000000000:ℚ),(217032949/10000000000:ℚ),(736967701/10000000000:ℚ)],![(736967701/10000000000:ℚ),(736967701/10000000000:ℚ),(217032949/10000000000:ℚ)],![(18936429/1000000000:ℚ),(18936429/1000000000:ℚ),(18936429/1000000000:ℚ)]]]

private def moving300BernsteinCell5CertifiedMean : Fin 7 → Fin 3 → ℚ :=
  ![![(239821879529/2880000000000:ℚ),(239821879529/2880000000000:ℚ),(54432533509/576000000000:ℚ)],![(239821879529/2880000000000:ℚ),(54432533509/576000000000:ℚ),(239821879529/2880000000000:ℚ)],![(-3353223557/1440000000000:ℚ),(-12805241797/960000000000:ℚ),(-12805241797/960000000000:ℚ)],![(54432533509/576000000000:ℚ),(239821879529/2880000000000:ℚ),(239821879529/2880000000000:ℚ)],![(-12805241797/960000000000:ℚ),(-3353223557/1440000000000:ℚ),(-12805241797/960000000000:ℚ)],![(-12805241797/960000000000:ℚ),(-12805241797/960000000000:ℚ),(-3353223557/1440000000000:ℚ)],![(95884086979/2880000000000:ℚ),(95884086979/2880000000000:ℚ),(95884086979/2880000000000:ℚ)]]

private theorem moving300BernsteinCell5CertifiedMeanEq : movingBernsteinMeanGainQ moving300BernsteinCell5CertifiedGain = moving300BernsteinCell5CertifiedMean := by
  have entry : ∀ r j, movingBernsteinMeanGainQ moving300BernsteinCell5CertifiedGain r j = moving300BernsteinCell5CertifiedMean r j := by decide +kernel
  exact funext fun r ↦ funext (entry r)

private def moving300BernsteinCell5CertifiedLeft : Fin 8 → Fin 8 → ℤ :=
  ![![(292312719:ℤ),(0:ℤ),(1563871:ℤ),(-86323736:ℤ),(-143450432:ℤ),(1563871:ℤ),(-143450432:ℤ),(-86323736:ℤ)],![(0:ℤ),(1275923151:ℤ),(645298374:ℤ),(-145014303:ℤ),(888742625:ℤ),(630624777:ℤ),(387180526:ℤ),(145014303:ℤ)],![(1563871:ℤ),(645298374:ℤ),(927447124:ℤ),(-1563871:ℤ),(282148750:ℤ),(714504611:ℤ),(212942512:ℤ),(0:ℤ)],![(-86323736:ℤ),(-145014303:ℤ),(-1563871:ℤ),(292312719:ℤ),(-1563871:ℤ),(-145014303:ℤ),(0:ℤ),(-86323736:ℤ)],![(-143450432:ℤ),(888742625:ℤ),(282148750:ℤ),(-1563871:ℤ),(912773527:ℤ),(456386763:ℤ),(198268916:ℤ),(145014303:ℤ)],![(1563871:ℤ),(630624777:ℤ),(714504611:ℤ),(-145014303:ℤ),(456386763:ℤ),(912773527:ℤ),(24030902:ℤ),(143450432:ℤ)],![(-143450432:ℤ),(387180526:ℤ),(212942512:ℤ),(0:ℤ),(198268916:ℤ),(24030902:ℤ),(411211428:ℤ),(143450432:ℤ)],![(-86323736:ℤ),(145014303:ℤ),(0:ℤ),(-86323736:ℤ),(145014303:ℤ),(143450432:ℤ),(143450432:ℤ),(292312719:ℤ)]]

private theorem moving300BernsteinCell5CertifiedLeftSymmetric : ∀ i j, moving300BernsteinCell5CertifiedLeft i j=moving300BernsteinCell5CertifiedLeft j i := by decide +kernel

private theorem moving300BernsteinCell5CertifiedLeftRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell5CertifiedGain (538/625:ℚ) (538/625:ℚ) i j-(moving300BernsteinCell5CertifiedLeft i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell5CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell5CertifiedLeftChecked :
    check 8 (fun i j => moving300BernsteinCell5CertifiedLeft i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell5CertifiedMiddle : Fin 8 → Fin 8 → ℤ :=
  ![![(289906105:ℤ),(0:ℤ),(-2961924:ℤ),(-85120429:ℤ),(-144772403:ℤ),(-2961924:ℤ),(-144772403:ℤ),(-85120429:ℤ)],![(0:ℤ),(1275194377:ℤ),(644517518:ℤ),(-141810479:ℤ),(885282874:ℤ),(630676859:ℤ),(389911503:ℤ),(141810479:ℤ)],![(-2961924:ℤ),(644517518:ℤ),(925031729:ℤ),(2961924:ℤ),(280514211:ℤ),(710201550:ℤ),(214830179:ℤ),(0:ℤ)],![(-85120429:ℤ),(-141810479:ℤ),(2961924:ℤ),(289906105:ℤ),(2961924:ℤ),(-141810479:ℤ),(0:ℤ),(-85120429:ℤ)],![(-144772403:ℤ),(885282874:ℤ),(280514211:ℤ),(2961924:ℤ),(911191070:ℤ),(455595535:ℤ),(200989520:ℤ),(141810479:ℤ)],![(-2961924:ℤ),(630676859:ℤ),(710201550:ℤ),(-141810479:ℤ),(455595535:ℤ),(911191070:ℤ),(25908196:ℤ),(144772403:ℤ)],![(-144772403:ℤ),(389911503:ℤ),(214830179:ℤ),(0:ℤ),(200989520:ℤ),(25908196:ℤ),(415819699:ℤ),(144772403:ℤ)],![(-85120429:ℤ),(141810479:ℤ),(0:ℤ),(-85120429:ℤ),(141810479:ℤ),(144772403:ℤ),(144772403:ℤ),(289906105:ℤ)]]

private theorem moving300BernsteinCell5CertifiedMiddleSymmetric : ∀ i j, moving300BernsteinCell5CertifiedMiddle i j=moving300BernsteinCell5CertifiedMiddle j i := by decide +kernel

private theorem moving300BernsteinCell5CertifiedMiddleRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell5CertifiedGain (538/625:ℚ) (548/625:ℚ) i j-(moving300BernsteinCell5CertifiedMiddle i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell5CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell5CertifiedMiddleChecked :
    check 8 (fun i j => moving300BernsteinCell5CertifiedMiddle i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell5CertifiedRight : Fin 8 → Fin 8 → ℤ :=
  ![![(287531199:ℤ),(0:ℤ),(-7438966:ℤ),(-83932976:ℤ),(-146095567:ℤ),(-7438966:ℤ),(-146095567:ℤ),(-83932976:ℤ)],![(0:ℤ),(1274623446:ℤ),(643814392:ℤ),(-138656601:ℤ),(881939523:ℤ),(630809055:ℤ),(392683923:ℤ),(138656601:ℤ)],![(-7438966:ℤ),(643814392:ℤ),(922771793:ℤ),(7438966:ℤ),(278957402:ℤ),(706013697:ℤ),(216758097:ℤ),(0:ℤ)],![(-83932976:ℤ),(-138656601:ℤ),(7438966:ℤ),(287531199:ℤ),(7438966:ℤ),(-138656601:ℤ),(0:ℤ),(-83932976:ℤ)],![(-146095567:ℤ),(881939523:ℤ),(278957402:ℤ),(7438966:ℤ),(909766456:ℤ),(454883228:ℤ),(203752760:ℤ),(138656601:ℤ)],![(-7438966:ℤ),(630809055:ℤ),(706013697:ℤ),(-138656601:ℤ),(454883228:ℤ),(909766456:ℤ),(27826933:ℤ),(146095567:ℤ)],![(-146095567:ℤ),(392683923:ℤ),(216758097:ℤ),(0:ℤ),(203752760:ℤ),(27826933:ℤ),(420510856:ℤ),(146095567:ℤ)],![(-83932976:ℤ),(138656601:ℤ),(0:ℤ),(-83932976:ℤ),(138656601:ℤ),(146095567:ℤ),(146095567:ℤ),(287531199:ℤ)]]

private theorem moving300BernsteinCell5CertifiedRightSymmetric : ∀ i j, moving300BernsteinCell5CertifiedRight i j=moving300BernsteinCell5CertifiedRight j i := by decide +kernel

private theorem moving300BernsteinCell5CertifiedRightRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell5CertifiedGain (548/625:ℚ) (548/625:ℚ) i j-(moving300BernsteinCell5CertifiedRight i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell5CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell5CertifiedRightChecked :
    check 8 (fun i j => moving300BernsteinCell5CertifiedRight i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

theorem moving300BernsteinCell5CertifiedControls (Z : Triple) (hZ : averageOffDiagonal Z=0) :
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell5CertifiedGain i r j:ℝ)) ((538/625:ℚ):ℚ) ((538/625:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell5CertifiedGain i r j:ℝ)) ((538/625:ℚ):ℚ) ((548/625:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell5CertifiedGain i r j:ℝ)) ((548/625:ℚ):ℚ) ((548/625:ℚ):ℚ) Z := by
  refine ⟨?_,?_,?_⟩
  · exact movingBernsteinControl_of_rational moving300BernsteinCell5CertifiedGain (538/625:ℚ) (538/625:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell5CertifiedLeft moving300BernsteinCell5CertifiedLeftSymmetric moving300BernsteinCell5CertifiedLeftRounding moving300BernsteinCell5CertifiedLeftChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell5CertifiedGain (538/625:ℚ) (548/625:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell5CertifiedMiddle moving300BernsteinCell5CertifiedMiddleSymmetric moving300BernsteinCell5CertifiedMiddleRounding moving300BernsteinCell5CertifiedMiddleChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell5CertifiedGain (548/625:ℚ) (548/625:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell5CertifiedRight moving300BernsteinCell5CertifiedRightSymmetric moving300BernsteinCell5CertifiedRightRounding moving300BernsteinCell5CertifiedRightChecked

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell5Weight0Corner0 : MinorBoxPowers := ⟨⟨(5990554389791,5994616039707),(5990554389791,5994616039707)⟩,⟨(9553250396663,9553827951589),(9553250396663,9553827951589)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(8277965562880,8284078893338),(8277965562880,8284078893338)⟩,⟨(49276688406266,49297318646417),(49293331079833,49313972658074)⟩⟩
private theorem minor300Cell5Weight0Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1618497017/10000000000 : ℝ)≤minorWeight p (6331/7500 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6331/7500:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1618497017/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight0Corner0.range
    (RatInterval.point (6331/7500:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight0Corner1 : MinorBoxPowers := ⟨⟨(5990554389791,5994616039707),(5990554389791,5994616039707)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(8536230676159,8541509617504),(8536230676159,8541509617504)⟩,⟨(52177263848860,52199892017158),(52194439317936,52217079445279)⟩⟩
private theorem minor300Cell5Weight0Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1618497017/10000000000 : ℝ)≤minorWeight p (6331/7500 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6331/7500:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1618497017/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight0Corner1.range
    (RatInterval.point (6331/7500:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight0Corner2 : MinorBoxPowers := ⟨⟨(7113133245887,7116339039265),(7113133245887,7116339039265)⟩,⟨(9553250396663,9553827951589),(9553250396663,9553827951589)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(8773703123957,8778187979193),(8773703123957,8778187979193)⟩,⟨(52877853966659,52900971145845),(52892189202269,52915316412991)⟩⟩
private theorem minor300Cell5Weight0Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1618497017/10000000000 : ℝ)≤minorWeight p (6701/7500 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (6701/7500:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1618497017/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight0Corner2.range
    (RatInterval.point (6701/7500:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight0Corner3 : MinorBoxPowers := ⟨⟨(7113133245887,7116339039265),(7113133245887,7116339039265)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(9047434805246,9050973320502),(9047434805246,9050973320502)⟩,⟨(55860184146636,55885409884149),(55874989070531,55900225381589)⟩⟩
private theorem minor300Cell5Weight0Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1618497017/10000000000 : ℝ)≤minorWeight p (6701/7500 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (6701/7500:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1618497017/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight0Corner3.range
    (RatInterval.point (6701/7500:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight0 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1618497017/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight0Corner0Sound p hp) (minor300Cell5Weight0Corner1Sound p hp) (minor300Cell5Weight0Corner2Sound p hp) (minor300Cell5Weight0Corner3Sound p hp)

private def minor300Cell5Weight1Corner0 : MinorBoxPowers := ⟨⟨(9553250396663,9553827951589),(9553250396663,9553827951589)⟩,⟨(9553250396663,9553827951589),(9553250396663,9553827951589)⟩,⟨(7113133245887,7116339039265),(7113133245887,7116339039265)⟩,⟨(9695214010415,9696386320913),(9695214010415,9696386320913)⟩,⟨(49961464877290,49982562845944),(49975333480952,49996440947974)⟩⟩
private theorem minor300Cell5Weight1Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1844069/10000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (6701/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (6701/7500:ℚ))
  have h0 : (((1844069/10000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (6701/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight1Corner1 : MinorBoxPowers := ⟨⟨(9553250396663,9553827951589),(9553250396663,9553827951589)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(7113133245887,7116339039265),(7113133245887,7116339039265)⟩,⟨(9997696006220,9997705005166),(9997696006220,9997705005166)⟩,⟨(52877853966659,52900971145845),(52892189202269,52915316412991)⟩⟩
private theorem minor300Cell5Weight1Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1844069/10000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (6701/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (6701/7500:ℚ))
  have h0 : (((1844069/10000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (6701/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight1Corner2 : MinorBoxPowers := ⟨⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(9553250396663,9553827951589),(9553250396663,9553827951589)⟩,⟨(7113133245887,7116339039265),(7113133245887,7116339039265)⟩,⟨(9997696006220,9997705005166),(9997696006220,9997705005166)⟩,⟨(52877853966659,52900971145845),(52892189202269,52915316412991)⟩⟩
private theorem minor300Cell5Weight1Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1844069/10000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (6701/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (6701/7500:ℚ))
  have h0 : (((1844069/10000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (6701/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight1Corner3 : MinorBoxPowers := ⟨⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(10459897953661,10460520905683),(10459897953661,10460520905683)⟩,⟨(7113133245887,7116339039265),(7113133245887,7116339039265)⟩,⟨(10308387275650,10309615169447),(10308387275650,10309615169447)⟩,⟨(55860184146636,55885409884149),(55874989070531,55900225381589)⟩⟩
private theorem minor300Cell5Weight1Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1844069/10000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (6701/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (6701/7500:ℚ))
  have h0 : (((1844069/10000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (6701/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight1 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1844069/10000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight1Corner0Sound p hp) (minor300Cell5Weight1Corner1Sound p hp) (minor300Cell5Weight1Corner2Sound p hp) (minor300Cell5Weight1Corner3Sound p hp)

private theorem minor300Cell5Weight2First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (2563/15000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (2563/15000 : ℝ)
  have h2 : (⟨(2563/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2563/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7241286609/10000000000000:ℚ), (48153203889/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1373/15000:ℚ) (7241286609,7310876039)) (right:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(38748777679181/5000000000000:ℚ), (1942700610189/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) (right:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77504796644971/10000000000000:ℚ), (77756177611449/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7905489257787/1000000000000:ℚ), (19905581468531/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1912563261/400000000000:ℚ), (48153203889/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) (right:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(19221260773/1000000000000:ℚ), (3875369849/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3943056204271/500000000000:ℚ), (39715056633197/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3943056204271/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight2Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2563/15000 : ℝ)^p+(197/100 : ℝ)^p) (2563/15000 : ℝ) := by
  let v0 : ℝ := (2563/15000 : ℝ)
  have h0 : (⟨(2563/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2563/15000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1912563261/400000000000:ℚ), (48153203889/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) (right:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(38748777679181/5000000000000:ℚ), (1942700610189/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) (right:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77545369439887/10000000000000:ℚ), (77756177611449/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19774069207171/2500000000000:ℚ), (19905581468531/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(19221260773/1000000000000:ℚ), (3875369849/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(39451254168117/5000000000000:ℚ), (39715056633197/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (39451254168117/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight2Data : MinorBoxPowers := ⟨⟨(47814081525,48153203889),(47814081525,48153203889)⟩,⟨(47814081525,48153203889),(47814081525,48153203889)⟩,⟨(77497555358362,77708024407560),(77497555358362,77708024407560)⟩,⟨(268214496469,272032622398),(268214496469,272032622398)⟩,⟨(305494625937009,305768902889507),(306883247993283,307159137268262)⟩⟩

theorem minor300Cell5Weight2 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(4452331/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight2First p hp y hy)
  have boundY : minorWeight p (2563/15000 : ℝ) y (197/100 : ℝ)≤minorWeight p (2563/15000 : ℝ) (2563/15000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (2563/15000 : ℝ) y,minorWeight_swap p (2563/15000 : ℝ) (2563/15000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2563/15000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (2563/15000:ℚ)) (RatInterval.point_contains (2563/15000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor300Cell5Weight2Data.range (RatInterval.point (2563/15000:ℚ)) (RatInterval.point (2563/15000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((4452331/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight3First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1373/15000 : ℝ)^p) (2563/15000 : ℝ) := by
  let v0 : ℝ := (1373/15000 : ℝ)
  have h0 : (⟨(1373/15000:ℚ), (1373/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1373/15000:ℚ)
  let v2 : ℝ := (2563/15000 : ℝ)
  have h2 : (⟨(2563/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2563/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(38748777679181/5000000000000:ℚ), (17017588362141/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) (right:=powerIntervalFromScaled (203/100:ℚ) (84847301502017,85087941810705)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7241286609/10000000000000:ℚ), (7310876039/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1373/15000:ℚ) (7241286609,7310876039)) (right:=powerIntervalFromScaled (1373/15000:ℚ) (7241286609,7310876039)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77504796644971/10000000000000:ℚ), (10636906585843/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7905489257787/1000000000000:ℚ), (43568769375613/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1912563261/400000000000:ℚ), (48153203889/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) (right:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(19221260773/1000000000000:ℚ), (3875369849/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3943056204271/500000000000:ℚ), (10868165767937/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3943056204271/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight3Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2563/15000 : ℝ)^p+(1373/15000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (2563/15000 : ℝ)
  have h0 : (⟨(2563/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2563/15000:ℚ)
  let v2 : ℝ := (1373/15000 : ℝ)
  have h2 : (⟨(1373/15000:ℚ), (1373/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1373/15000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1912563261/400000000000:ℚ), (48153203889/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) (right:=powerIntervalFromScaled (2563/15000:ℚ) (47814081525,48153203889)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(7241286609/10000000000000:ℚ), (7310876039/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1373/15000:ℚ) (7241286609,7310876039)) (right:=powerIntervalFromScaled (1373/15000:ℚ) (7241286609,7310876039)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(27527684067/5000000000000:ℚ), (6933009991/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(7019559437/1250000000000:ℚ), (56795217847/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(38748777679181/5000000000000:ℚ), (1942700610189/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) (right:=powerIntervalFromScaled (197/100:ℚ) (77497555358362,77708024407560)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(62308034508123/2000000000000:ℚ), (156348545108011/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-156320466870263/5000000000000:ℚ), (-19467711082673/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-19467711082673/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight3Data : MinorBoxPowers := ⟨⟨(47814081525,48153203889),(47814081525,48153203889)⟩,⟨(77497555358362,77708024407560),(77497555358362,77708024407560)⟩,⟨(7241286609,7310876039),(7241286609,7310876039)⟩,⟨(3279250089349,3293563527966),(3279250089349,3293563527966)⟩,⟨(305228085831383,305502053494920),(306614449248817,306890026293755)⟩⟩

theorem minor300Cell5Weight3 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1373/15000 : ℝ)^p) : minorWeight p x y z≤(26976249/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1373/15000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight3First p hp y hy)
  have boundY : minorWeight p (2563/15000 : ℝ) y (1373/15000 : ℝ)≤minorWeight p (2563/15000 : ℝ) (197/100 : ℝ) (1373/15000 : ℝ) := by
    rw [minorWeight_swap p (2563/15000 : ℝ) y,minorWeight_swap p (2563/15000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(2563/15000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (2563/15000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (1373/15000:ℚ))
  have exactUpper : ((minor300Cell5Weight3Data.range (RatInterval.point (2563/15000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (1373/15000:ℚ))).hi:ℝ)≤
      (((26976249/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight4Corner0 : MinorBoxPowers := ⟨⟨(12494618338685,12498304594945),(12494618338685,12498304594945)⟩,⟨(12494618338685,12498304594945),(12494618338685,12498304594945)⟩,⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(11623477054727,11630336557662),(11623477054727,11630336557662)⟩,⟨(108473870039807,108541759306424),(108555396167407,108623357875846)⟩⟩
private theorem minor300Cell5Weight4Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (119604033/1250000000 : ℝ)≤minorWeight p (4037/3750 : ℝ) (4037/3750 : ℝ) (4447/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4037/3750:ℚ))
    (RatInterval.point_contains (4037/3750:ℚ)) (RatInterval.point_contains (4447/3750:ℚ))
  have h0 : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight4Corner0.range
    (RatInterval.point (4037/3750:ℚ)) (RatInterval.point (4037/3750:ℚ))
    (RatInterval.point (4447/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight4Corner1 : MinorBoxPowers := ⟨⟨(12494618338685,12498304594945),(12494618338685,12498304594945)⟩,⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(12828757927138,12841296200884),(12828757927138,12841296200884)⟩,⟨(127484172217037,127569365678387),(127606933306365,127692241060678)⟩⟩
private theorem minor300Cell5Weight4Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (119604033/1250000000 : ℝ)≤minorWeight p (4037/3750 : ℝ) (4447/3750 : ℝ) (4447/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4037/3750:ℚ))
    (RatInterval.point_contains (4447/3750:ℚ)) (RatInterval.point_contains (4447/3750:ℚ))
  have h0 : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight4Corner1.range
    (RatInterval.point (4037/3750:ℚ)) (RatInterval.point (4447/3750:ℚ))
    (RatInterval.point (4447/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight4Corner2 : MinorBoxPowers := ⟨⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(12494618338685,12498304594945),(12494618338685,12498304594945)⟩,⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(12828757927138,12841296200884),(12828757927138,12841296200884)⟩,⟨(127484172217037,127569365678387),(127606933306365,127692241060678)⟩⟩
private theorem minor300Cell5Weight4Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (119604033/1250000000 : ℝ)≤minorWeight p (4447/3750 : ℝ) (4037/3750 : ℝ) (4447/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (4447/3750:ℚ))
    (RatInterval.point_contains (4037/3750:ℚ)) (RatInterval.point_contains (4447/3750:ℚ))
  have h0 : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight4Corner2.range
    (RatInterval.point (4447/3750:ℚ)) (RatInterval.point (4037/3750:ℚ))
    (RatInterval.point (4447/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight4Corner3 : MinorBoxPowers := ⟨⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(16733558348549,16744972777739),(16733558348549,16744972777739)⟩,⟨(14159018783985,14178341899334),(14159018783985,14178341899334)⟩,⟨(147705301026464,147809718825980),(147873485007302,147978065898023)⟩⟩
private theorem minor300Cell5Weight4Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (119604033/1250000000 : ℝ)≤minorWeight p (4447/3750 : ℝ) (4447/3750 : ℝ) (4447/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (4447/3750:ℚ))
    (RatInterval.point_contains (4447/3750:ℚ)) (RatInterval.point_contains (4447/3750:ℚ))
  have h0 : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight4Corner3.range
    (RatInterval.point (4447/3750:ℚ)) (RatInterval.point (4447/3750:ℚ))
    (RatInterval.point (4447/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight4 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (119604033/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight4Corner0Sound p hp) (minor300Cell5Weight4Corner1Sound p hp) (minor300Cell5Weight4Corner2Sound p hp) (minor300Cell5Weight4Corner3Sound p hp)

private def minor300Cell5Weight5Corner0 : MinorBoxPowers := ⟨⟨(5639979634150,5644253795871),(5639979634150,5644253795871)⟩,⟨(9120060606923,9121171833892),(9120060606923,9121171833892)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(7984188393452,7991212638234),(7984188393452,7991212638234)⟩,⟨(48300446240990,48320414000367),(48321399190035,48341381114098)⟩⟩
private theorem minor300Cell5Weight5Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (773654481/5000000000 : ℝ)≤minorWeight p (3103/3750 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (3103/3750:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773654481/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight5Corner0.range
    (RatInterval.point (3103/3750:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight5Corner1 : MinorBoxPowers := ⟨⟨(5639979634150,5644253795871),(5639979634150,5644253795871)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(8490276581040,8495706240370),(8490276581040,8495706240370)⟩,⟨(54123657082498,54147649831998),(54146184393671,54170193045576)⟩⟩
private theorem minor300Cell5Weight5Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (773654481/5000000000 : ℝ)≤minorWeight p (3103/3750 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (3103/3750:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773654481/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight5Corner1.range
    (RatInterval.point (3103/3750:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight5Corner2 : MinorBoxPowers := ⟨⟨(7522004383003,7524838129847),(7522004383003,7524838129847)⟩,⟨(9120060606923,9121171833892),(9120060606923,9121171833892)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(8801927700682,8806316498324),(8801927700682,8806316498324)⟩,⟨(54348294430549,54372445865294),(54365523353622,54389686969069)⟩⟩
private theorem minor300Cell5Weight5Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (773654481/5000000000 : ℝ)≤minorWeight p (3413/3750 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3413/3750:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773654481/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight5Corner2.range
    (RatInterval.point (3413/3750:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight5Corner3 : MinorBoxPowers := ⟨⟨(7522004383003,7524838129847),(7522004383003,7524838129847)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(9359849360067,9362268458673),(9359849360067,9362268458673)⟩,⟨(60443983587148,60472530970102),(60462585741489,60491146795349)⟩⟩
private theorem minor300Cell5Weight5Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (773654481/5000000000 : ℝ)≤minorWeight p (3413/3750 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3413/3750:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773654481/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight5Corner3.range
    (RatInterval.point (3413/3750:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight5 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (773654481/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight5Corner0Sound p hp) (minor300Cell5Weight5Corner1Sound p hp) (minor300Cell5Weight5Corner2Sound p hp) (minor300Cell5Weight5Corner3Sound p hp)

private def minor300Cell5Weight6Corner0 : MinorBoxPowers := ⟨⟨(9120060606923,9121171833892),(9120060606923,9121171833892)⟩,⟨(9120060606923,9121171833892),(9120060606923,9121171833892)⟩,⟨(7522004383003,7524838129847),(7522004383003,7524838129847)⟩,⟨(9395253698487,9397543353297),(9395253698487,9397543353297)⟩,⟨(48515077895039,48535190863282),(48530969634984,48551093364699)⟩⟩
private theorem minor300Cell5Weight6Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (219485651/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (3413/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (3413/3750:ℚ))
  have h0 : (((219485651/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (3413/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight6Corner1 : MinorBoxPowers := ⟨⟨(9120060606923,9121171833892),(9120060606923,9121171833892)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(7522004383003,7524838129847),(7522004383003,7524838129847)⟩,⟨(9990784099560,9990820082646),(9990784099560,9990820082646)⟩,⟨(54348294430549,54372445865294),(54365523353622,54389686969069)⟩⟩
private theorem minor300Cell5Weight6Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (219485651/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (3413/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (3413/3750:ℚ))
  have h0 : (((219485651/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (3413/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight6Corner2 : MinorBoxPowers := ⟨⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(9120060606923,9121171833892),(9120060606923,9121171833892)⟩,⟨(7522004383003,7524838129847),(7522004383003,7524838129847)⟩,⟨(9990784099560,9990820082646),(9990784099560,9990820082646)⟩,⟨(54348294430549,54372445865294),(54365523353622,54389686969069)⟩⟩
private theorem minor300Cell5Weight6Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (219485651/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (3413/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (3413/3750:ℚ))
  have h0 : (((219485651/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (3413/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight6Corner3 : MinorBoxPowers := ⟨⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(10933731850115,10935024678616),(10933731850115,10935024678616)⟩,⟨(7522004383003,7524838129847),(7522004383003,7524838129847)⟩,⟨(10621550991701,10624062971299),(10621550991701,10624062971299)⟩,⟨(60443983587148,60472530970102),(60462585741489,60491146795349)⟩⟩
private theorem minor300Cell5Weight6Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (219485651/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (3413/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (3413/3750:ℚ))
  have h0 : (((219485651/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (3413/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight6 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (219485651/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight6Corner0Sound p hp) (minor300Cell5Weight6Corner1Sound p hp) (minor300Cell5Weight6Corner2Sound p hp) (minor300Cell5Weight6Corner3Sound p hp)

private theorem minor300Cell5Weight7First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (1519/7500 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (1519/7500 : ℝ)
  have h2 : (⟨(1519/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1519/7500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2005430771/10000000000000:ℚ), (80467305999/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (449/7500:ℚ) (2005430771,2028144690)) (right:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(73987989182137/10000000000000:ℚ), (74184373152071/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) (right:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18497498653227/2500000000000:ℚ), (7426484045807/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37734897252583/5000000000000:ℚ), (9505899578633/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(79954966869/10000000000000:ℚ), (80467305999/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) (right:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(321418966813/10000000000000:ℚ), (16190021967/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(37572997032913/5000000000000:ℚ), (75725777662251/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (37572997032913/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight7Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1519/7500 : ℝ)^p+(97/50 : ℝ)^p) (1519/7500 : ℝ) := by
  let v0 : ℝ := (1519/7500 : ℝ)
  have h0 : (⟨(1519/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1519/7500:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(79954966869/10000000000000:ℚ), (80467305999/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) (right:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(73987989182137/10000000000000:ℚ), (74184373152071/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) (right:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37033972074503/5000000000000:ℚ), (7426484045807/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37774651515993/5000000000000:ℚ), (9505899578633/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(321418966813/10000000000000:ℚ), (16190021967/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37612751296323/5000000000000:ℚ), (75725777662251/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37612751296323/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight7Data : MinorBoxPowers := ⟨⟨(79954966869,80467305999),(79954966869,80467305999)⟩,⟨(79954966869,80467305999),(79954966869,80467305999)⟩,⟨(73987989182137,74184373152071),(73987989182137,74184373152071)⟩,⟨(379931107360,384815787688),(379931107360,384815787688)⟩,⟨(283194946079359,283443563529557),(284454343569984,284704398202513)⟩⟩

theorem minor300Cell5Weight7 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(13588371/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight7First p hp y hy)
  have boundY : minorWeight p (1519/7500 : ℝ) y (97/50 : ℝ)≤minorWeight p (1519/7500 : ℝ) (1519/7500 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (1519/7500 : ℝ) y,minorWeight_swap p (1519/7500 : ℝ) (1519/7500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1519/7500 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (1519/7500:ℚ)) (RatInterval.point_contains (1519/7500:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor300Cell5Weight7Data.range (RatInterval.point (1519/7500:ℚ)) (RatInterval.point (1519/7500:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((13588371/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight8First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(449/7500 : ℝ)^p) (1519/7500 : ℝ) := by
  let v0 : ℝ := (449/7500 : ℝ)
  have h0 : (⟨(449/7500:ℚ), (449/7500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (449/7500:ℚ)
  let v2 : ℝ := (1519/7500 : ℝ)
  have h2 : (⟨(1519/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1519/7500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(73987989182137/10000000000000:ℚ), (88947649160301/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) (right:=powerIntervalFromScaled (103/50:ℚ) (88690888471263,88947649160301)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2005430771/10000000000000:ℚ), (202814469/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (449/7500:ℚ) (2005430771,2028144690)) (right:=powerIntervalFromScaled (449/7500:ℚ) (2005430771,2028144690)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18497498653227/2500000000000:ℚ), (88949677304991/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37734897252583/5000000000000:ℚ), (91084469560311/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(79954966869/10000000000000:ℚ), (80467305999/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) (right:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(321418966813/10000000000000:ℚ), (16190021967/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(37572997032913/5000000000000:ℚ), (45381525296749/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (37572997032913/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight8Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1519/7500 : ℝ)^p+(449/7500 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (1519/7500 : ℝ)
  have h0 : (⟨(1519/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1519/7500:ℚ)
  let v2 : ℝ := (449/7500 : ℝ)
  have h2 : (⟨(449/7500:ℚ), (449/7500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (449/7500:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79954966869/10000000000000:ℚ), (80467305999/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) (right:=powerIntervalFromScaled (1519/7500:ℚ) (79954966869,80467305999)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2005430771/10000000000000:ℚ), (202814469/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (449/7500:ℚ) (2005430771,2028144690)) (right:=powerIntervalFromScaled (449/7500:ℚ) (2005430771,2028144690)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(2049009941/250000000000:ℚ), (82495450689/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(10449950699/1250000000000:ℚ), (42237670753/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(73987989182137/10000000000000:ℚ), (74184373152071/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) (right:=powerIntervalFromScaled (97/50:ℚ) (73987989182137,74184373152071)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(29743171651219/1000000000000:ℚ), (149258958781967/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-149217158979171/5000000000000:ℚ), (-74336810292671/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-74336810292671/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight8Data : MinorBoxPowers := ⟨⟨(79954966869,80467305999),(79954966869,80467305999)⟩,⟨(73987989182137,74184373152071),(73987989182137,74184373152071)⟩,⟨(2005430771,2028144690),(2005430771,2028144690)⟩,⟨(3842035719322,3856418922845),(3842035719322,3856418922845)⟩,⟨(282698272519613,282946323586793),(283953661252170,284203144346961)⟩⟩

theorem minor300Cell5Weight8 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(449/7500 : ℝ)^p) : minorWeight p x y z≤(68207331/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(449/7500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight8First p hp y hy)
  have boundY : minorWeight p (1519/7500 : ℝ) y (449/7500 : ℝ)≤minorWeight p (1519/7500 : ℝ) (97/50 : ℝ) (449/7500 : ℝ) := by
    rw [minorWeight_swap p (1519/7500 : ℝ) y,minorWeight_swap p (1519/7500 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(1519/7500 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (1519/7500:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (449/7500:ℚ))
  have exactUpper : ((minor300Cell5Weight8Data.range (RatInterval.point (1519/7500:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (449/7500:ℚ))).hi:ℝ)≤
      (((68207331/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight9Corner0 : MinorBoxPowers := ⟨⟨(10929457992094,10930744654943),(10929457992094,10930744654943)⟩,⟨(10929457992094,10930744654943),(10929457992094,10930744654943)⟩,⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(10618746266074,10621246582292),(10618746266074,10621246582292)⟩,⟨(103907323135826,103971180759501),(103985396257519,104049322372704)⟩⟩
private theorem minor300Cell5Weight9Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (212987091/2500000000 : ℝ)≤minorWeight p (1931/1875 : ℝ) (1931/1875 : ℝ) (2311/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1931/1875:ℚ))
    (RatInterval.point_contains (1931/1875:ℚ)) (RatInterval.point_contains (2311/1875:ℚ))
  have h0 : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight9Corner0.range
    (RatInterval.point (1931/1875:ℚ)) (RatInterval.point (1931/1875:ℚ))
    (RatInterval.point (2311/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight9Corner1 : MinorBoxPowers := ⟨⟨(10929457992094,10930744654943),(10929457992094,10930744654943)⟩,⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(12754142607258,12766315916906),(12754142607258,12766315916906)⟩,⟨(139613293792572,139709925152851),(139770542572259,139867324091914)⟩⟩
private theorem minor300Cell5Weight9Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (212987091/2500000000 : ℝ)≤minorWeight p (1931/1875 : ℝ) (2311/1875 : ℝ) (2311/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1931/1875:ℚ))
    (RatInterval.point_contains (2311/1875:ℚ)) (RatInterval.point_contains (2311/1875:ℚ))
  have h0 : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight9Corner1.range
    (RatInterval.point (1931/1875:ℚ)) (RatInterval.point (2311/1875:ℚ))
    (RatInterval.point (2311/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight9Corner2 : MinorBoxPowers := ⟨⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(10929457992094,10930744654943),(10929457992094,10930744654943)⟩,⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(12754142607258,12766315916906),(12754142607258,12766315916906)⟩,⟨(139613293792572,139709925152851),(139770542572259,139867324091914)⟩⟩
private theorem minor300Cell5Weight9Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (212987091/2500000000 : ℝ)≤minorWeight p (2311/1875 : ℝ) (1931/1875 : ℝ) (2311/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2311/1875:ℚ))
    (RatInterval.point_contains (1931/1875:ℚ)) (RatInterval.point_contains (2311/1875:ℚ))
  have h0 : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight9Corner2.range
    (RatInterval.point (2311/1875:ℚ)) (RatInterval.point (1931/1875:ℚ))
    (RatInterval.point (2311/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight9Corner3 : MinorBoxPowers := ⟨⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(18802343983567,18818074710319),(18802343983567,18818074710319)⟩,⟨(15318960409289,15344603933965),(15318960409289,15344603933965)⟩,⟨(179424048997205,179560057093699),(179674638300365,179810902213203)⟩⟩
private theorem minor300Cell5Weight9Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (212987091/2500000000 : ℝ)≤minorWeight p (2311/1875 : ℝ) (2311/1875 : ℝ) (2311/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2311/1875:ℚ))
    (RatInterval.point_contains (2311/1875:ℚ)) (RatInterval.point_contains (2311/1875:ℚ))
  have h0 : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight9Corner3.range
    (RatInterval.point (2311/1875:ℚ)) (RatInterval.point (2311/1875:ℚ))
    (RatInterval.point (2311/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight9 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (212987091/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight9Corner0Sound p hp) (minor300Cell5Weight9Corner1Sound p hp) (minor300Cell5Weight9Corner2Sound p hp) (minor300Cell5Weight9Corner3Sound p hp)

private def minor300Cell5Weight10Corner0 : MinorBoxPowers := ⟨⟨(5303409348430,5307860433407),(5303409348430,5307860433407)⟩,⟨(8700219219316,8701821736322),(8700219219316,8701821736322)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(7695753035128,7703630675507),(7695753035128,7703630675507)⟩,⟨(47461258963211,47480661385878),(47486385591743,47505804885255)⟩⟩
private theorem minor300Cell5Weight10Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1480181971/10000000000 : ℝ)≤minorWeight p (2027/2500 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2027/2500:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1480181971/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight10Corner0.range
    (RatInterval.point (2027/2500:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight10Corner1 : MinorBoxPowers := ⟨⟨(5303409348430,5307860433407),(5303409348430,5307860433407)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(8439228601554,8444824549915),(8439228601554,8444824549915)⟩,⟨(56239486101959,56264983057792),(56267743885076,56293261073470)⟩⟩
private theorem minor300Cell5Weight10Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1480181971/10000000000 : ℝ)≤minorWeight p (2027/2500 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2027/2500:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1480181971/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight10Corner1.range
    (RatInterval.point (2027/2500:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight10Corner2 : MinorBoxPowers := ⟨⟨(7946314323402,7948730926159),(7946314323402,7948730926159)⟩,⟨(8700219219316,8701821736322),(8700219219316,8701821736322)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(8825049341163,8829359185602),(8825049341163,8829359185602)⟩,⟨(55977677715740,56002987394451),(55997749804747,56023073830087)⟩⟩
private theorem minor300Cell5Weight10Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1480181971/10000000000 : ℝ)≤minorWeight p (2317/2500 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2317/2500:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1480181971/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight10Corner2.range
    (RatInterval.point (2317/2500:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight10Corner3 : MinorBoxPowers := ⟨⟨(7946314323402,7948730926159),(7946314323402,7948730926159)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(9677624589836,9678863428337),(9677624589836,9678863428337)⟩,⟨(65326312718821,65358498425113),(65349113548589,65381316476738)⟩⟩
private theorem minor300Cell5Weight10Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1480181971/10000000000 : ℝ)≤minorWeight p (2317/2500 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2317/2500:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1480181971/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight10Corner3.range
    (RatInterval.point (2317/2500:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight10 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1480181971/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight10Corner0Sound p hp) (minor300Cell5Weight10Corner1Sound p hp) (minor300Cell5Weight10Corner2Sound p hp) (minor300Cell5Weight10Corner3Sound p hp)

private def minor300Cell5Weight11Corner0 : MinorBoxPowers := ⟨⟨(8700219219316,8701821736322),(8700219219316,8701821736322)⟩,⟨(8700219219316,8701821736322),(8700219219316,8701821736322)⟩,⟨(7946314323402,7948730926159),(7946314323402,7948730926159)⟩,⟨(9100115510857,9103468169572),(9100115510857,9103468169572)⟩,⟨(47216690335991,47235928730001),(47234168338582,47253418443819)⟩⟩
private theorem minor300Cell5Weight11Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1673183493/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (2317/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (2317/2500:ℚ))
  have h0 : (((1673183493/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (2317/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight11Corner1 : MinorBoxPowers := ⟨⟨(8700219219316,8701821736322),(8700219219316,8701821736322)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(7946314323402,7948730926159),(7946314323402,7948730926159)⟩,⟨(9979264504216,9979345418542),(9979264504216,9979345418542)⟩,⟨(55977677715740,56002987394451),(55997749804747,56023073830087)⟩⟩
private theorem minor300Cell5Weight11Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1673183493/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (2317/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (2317/2500:ℚ))
  have h0 : (((1673183493/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (2317/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight11Corner2 : MinorBoxPowers := ⟨⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(8700219219316,8701821736322),(8700219219316,8701821736322)⟩,⟨(7946314323402,7948730926159),(7946314323402,7948730926159)⟩,⟨(9979264504216,9979345418542),(9979264504216,9979345418542)⟩,⟨(55977677715740,56002987394451),(55997749804747,56023073830087)⟩⟩
private theorem minor300Cell5Weight11Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1673183493/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (2317/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (2317/2500:ℚ))
  have h0 : (((1673183493/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (2317/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight11Corner3 : MinorBoxPowers := ⟨⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(11421711788997,11423722958762),(11421711788997,11423722958762)⟩,⟨(7946314323402,7948730926159),(7946314323402,7948730926159)⟩,⟨(10939493951923,10943346809863),(10939493951923,10943346809863)⟩,⟨(65326312718821,65358498425113),(65349113548589,65381316476738)⟩⟩
private theorem minor300Cell5Weight11Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1673183493/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (2317/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (2317/2500:ℚ))
  have h0 : (((1673183493/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (2317/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight11 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1673183493/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight11Corner0Sound p hp) (minor300Cell5Weight11Corner1Sound p hp) (minor300Cell5Weight11Corner2Sound p hp) (minor300Cell5Weight11Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell5Weight12First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (1171/5000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (1171/5000 : ℝ)
  have h2 : (⟨(1171/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1171/5000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(205851151/10000000000000:ℚ), (124782134417/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141/5000:ℚ) (205851151,208810489)) (right:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17646589281969/2500000000000:ℚ), (35384650217161/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) (right:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70586562979027/10000000000000:ℚ), (70894082568739/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71998294238607/10000000000000:ℚ), (72595540550389/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(124059708843/10000000000000:ℚ), (124782134417/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) (right:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(124680007387/2500000000000:ℚ), (100424661779/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4468510683107/625000000000:ℚ), (72096820520841/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4468510683107/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight12Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1171/5000 : ℝ)^p+(191/100 : ℝ)^p) (1171/5000 : ℝ) := by
  let v0 : ℝ := (1171/5000 : ℝ)
  have h0 : (⟨(1171/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1171/5000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(124059708843/10000000000000:ℚ), (124782134417/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) (right:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17646589281969/2500000000000:ℚ), (35384650217161/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) (right:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70710416836719/10000000000000:ℚ), (70894082568739/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72124625173453/10000000000000:ℚ), (72595540550389/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(124680007387/2500000000000:ℚ), (100424661779/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(35811250932279/5000000000000:ℚ), (72096820520841/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (35811250932279/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight12Data : MinorBoxPowers := ⟨⟨(124059708843,124782134417),(124059708843,124782134417)⟩,⟨(124059708843,124782134417),(124059708843,124782134417)⟩,⟨(70586357127876,70769300434322),(70586357127876,70769300434322)⟩,⟨(511580464874,517555892030),(511580464874,517555892030)⟩,⟨(262392490299966,262617586671818),(263533373383880,263759748808338)⟩⟩

theorem minor300Cell5Weight12 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(9862247/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight12First p hp y hy)
  have boundY : minorWeight p (1171/5000 : ℝ) y (191/100 : ℝ)≤minorWeight p (1171/5000 : ℝ) (1171/5000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (1171/5000 : ℝ) y,minorWeight_swap p (1171/5000 : ℝ) (1171/5000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1171/5000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (1171/5000:ℚ)) (RatInterval.point_contains (1171/5000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor300Cell5Weight12Data.range (RatInterval.point (1171/5000:ℚ)) (RatInterval.point (1171/5000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((9862247/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight13First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(141/5000 : ℝ)^p) (1171/5000 : ℝ) := by
  let v0 : ℝ := (141/5000 : ℝ)
  have h0 : (⟨(141/5000:ℚ), (141/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (141/5000:ℚ)
  let v2 : ℝ := (1171/5000 : ℝ)
  have h2 : (⟨(1171/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1171/5000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17646589281969/2500000000000:ℚ), (23230704358343/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) (right:=powerIntervalFromScaled (209/100:ℚ) (92649223551073,92922817433372)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(205851151/10000000000000:ℚ), (208810489/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141/5000:ℚ) (205851151,208810489)) (right:=powerIntervalFromScaled (141/5000:ℚ) (205851151,208810489)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70586562979027/10000000000000:ℚ), (92923026243861/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71998294238607/10000000000000:ℚ), (47576589436857/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(124059708843/10000000000000:ℚ), (124782134417/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) (right:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(124680007387/2500000000000:ℚ), (100424661779/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4468510683107/625000000000:ℚ), (47327229422083/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4468510683107/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight13Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1171/5000 : ℝ)^p+(141/5000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (1171/5000 : ℝ)
  have h0 : (⟨(1171/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1171/5000:ℚ)
  let v2 : ℝ := (141/5000 : ℝ)
  have h2 : (⟨(141/5000:ℚ), (141/5000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (141/5000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(124059708843/10000000000000:ℚ), (124782134417/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) (right:=powerIntervalFromScaled (1171/5000:ℚ) (124059708843,124782134417)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(205851151/10000000000000:ℚ), (208810489/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141/5000:ℚ) (205851151,208810489)) (right:=powerIntervalFromScaled (141/5000:ℚ) (205851151,208810489)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(62132779997/5000000000000:ℚ), (62495472453/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(126750871193/10000000000000:ℚ), (3999710237/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17646589281969/2500000000000:ℚ), (35384650217161/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) (right:=powerIntervalFromScaled (191/100:ℚ) (70586357127876,70769300434322)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(283757155654061/10000000000000:ℚ), (556202470601/19531250000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-284648914076519/10000000000000:ℚ), (-283629164926477/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-283629164926477/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight13Data : MinorBoxPowers := ⟨⟨(124059708843,124782134417),(124059708843,124782134417)⟩,⟨(70586357127876,70769300434322),(70586357127876,70769300434322)⟩,⟨(205851151,208810489),(205851151,208810489)⟩,⟨(4387681998957,4401823890133),(4387681998957,4401823890133)⟩,⟨(261627271270114,261851510479081),(262762371131471,262987882036997)⟩⟩

theorem minor300Cell5Weight13 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(141/5000 : ℝ)^p) : minorWeight p x y z≤(1682479/100000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(141/5000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight13First p hp y hy)
  have boundY : minorWeight p (1171/5000 : ℝ) y (141/5000 : ℝ)≤minorWeight p (1171/5000 : ℝ) (191/100 : ℝ) (141/5000 : ℝ) := by
    rw [minorWeight_swap p (1171/5000 : ℝ) y,minorWeight_swap p (1171/5000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(1171/5000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (1171/5000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (141/5000:ℚ))
  have exactUpper : ((minor300Cell5Weight13Data.range (RatInterval.point (1171/5000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (141/5000:ℚ))).hi:ℝ)≤
      (((1682479/100000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight14Corner0 : MinorBoxPowers := ⟨⟨(9500555831800,9501199714678),(9500555831800,9501199714678)⟩,⟨(9500555831800,9501199714678),(9500555831800,9501199714678)⟩,⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(9658964046768,9660273328543),(9658964046768,9660273328543)⟩,⟨(101257354789430,101318896879298),(101350299534554,101411922533721)⟩⟩
private theorem minor300Cell5Weight14Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (152368369/2000000000 : ℝ)≤minorWeight p (1229/1250 : ℝ) (1229/1250 : ℝ) (1599/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1229/1250:ℚ))
    (RatInterval.point_contains (1229/1250:ℚ)) (RatInterval.point_contains (1599/1250:ℚ))
  have h0 : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight14Corner0.range
    (RatInterval.point (1229/1250:ℚ)) (RatInterval.point (1229/1250:ℚ))
    (RatInterval.point (1599/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight14Corner1 : MinorBoxPowers := ⟨⟨(9500555831800,9501199714678),(9500555831800,9501199714678)⟩,⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(12634903433556,12646497086704),(12634903433556,12646497086704)⟩,⟨(154498683812478,154609728694611),(154709234375805,154820485926254)⟩⟩
private theorem minor300Cell5Weight14Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (152368369/2000000000 : ℝ)≤minorWeight p (1229/1250 : ℝ) (1599/1250 : ℝ) (1599/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1229/1250:ℚ))
    (RatInterval.point_contains (1599/1250:ℚ)) (RatInterval.point_contains (1599/1250:ℚ))
  have h0 : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight14Corner1.range
    (RatInterval.point (1229/1250:ℚ)) (RatInterval.point (1599/1250:ℚ))
    (RatInterval.point (1599/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight14Corner2 : MinorBoxPowers := ⟨⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(9500555831800,9501199714678),(9500555831800,9501199714678)⟩,⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(12634903433556,12646497086704),(12634903433556,12646497086704)⟩,⟨(154498683812478,154609728694611),(154709234375805,154820485926254)⟩⟩
private theorem minor300Cell5Weight14Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (152368369/2000000000 : ℝ)≤minorWeight p (1599/1250 : ℝ) (1229/1250 : ℝ) (1599/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1599/1250:ℚ))
    (RatInterval.point_contains (1229/1250:ℚ)) (RatInterval.point_contains (1599/1250:ℚ))
  have h0 : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight14Corner2.range
    (RatInterval.point (1599/1250:ℚ)) (RatInterval.point (1229/1250:ℚ))
    (RatInterval.point (1599/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight14Corner3 : MinorBoxPowers := ⟨⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(21035562088269,21056291051623),(21035562088269,21056291051623)⟩,⟨(16525493570005,16558078877773),(16525493570005,16558078877773)⟩,⟨(216383993011186,216558662967800),(216739964549053,216915015431050)⟩⟩
private theorem minor300Cell5Weight14Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (152368369/2000000000 : ℝ)≤minorWeight p (1599/1250 : ℝ) (1599/1250 : ℝ) (1599/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1599/1250:ℚ))
    (RatInterval.point_contains (1599/1250:ℚ)) (RatInterval.point_contains (1599/1250:ℚ))
  have h0 : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight14Corner3.range
    (RatInterval.point (1599/1250:ℚ)) (RatInterval.point (1599/1250:ℚ))
    (RatInterval.point (1599/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight14 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (152368369/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight14Corner0Sound p hp) (minor300Cell5Weight14Corner1Sound p hp) (minor300Cell5Weight14Corner2Sound p hp) (minor300Cell5Weight14Corner3Sound p hp)

private def minor300Cell5Weight15Corner0 : MinorBoxPowers := ⟨⟨(4980554758368,4985149025336),(4980554758368,4985149025336)⟩,⟨(8293514900832,8295567813205),(8293514900832,8295567813205)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(7412655040025,7421329339257),(7412655040025,7421329339257)⟩,⟨(46755515837865,46774445835332),(46784710452405,46803659937594)⟩⟩
private theorem minor300Cell5Weight15Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1416834057/10000000000 : ℝ)≤minorWeight p (1489/1875 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1489/1875:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1416834057/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight15Corner0.range
    (RatInterval.point (1489/1875:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight15Corner1 : MinorBoxPowers := ⟨⟨(4980554758368,4985149025336),(4980554758368,4985149025336)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(8383088942419,8388866377562),(8383088942419,8388866377562)⟩,⟨(58531401459762,58558551377019),(58565808524990,58592983439040)⟩⟩
private theorem minor300Cell5Weight15Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1416834057/10000000000 : ℝ)≤minorWeight p (1489/1875 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1489/1875:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1416834057/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight15Corner1.range
    (RatInterval.point (1489/1875:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight15Corner2 : MinorBoxPowers := ⟨⟨(8386352635773,8388305012815),(8386352635773,8388305012815)⟩,⟨(8293514900832,8295567813205),(8293514900832,8295567813205)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(8843067099934,8847315255819),(8843067099934,8847315255819)⟩,⟨(57771907200987,57798506702768),(57794778323808,57821394362468)⟩⟩
private theorem minor300Cell5Weight15Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1416834057/10000000000 : ℝ)≤minorWeight p (1769/1875 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1769/1875:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1416834057/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight15Corner2.range
    (RatInterval.point (1769/1875:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight15Corner3 : MinorBoxPowers := ⟨⟨(8386352635773,8388305012815),(8386352635773,8388305012815)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(10000761600567,10000764587353),(10000761600567,10000764587353)⟩,⟨(70521660039864,70557822520106),(70549087312684,70585271060630)⟩⟩
private theorem minor300Cell5Weight15Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1416834057/10000000000 : ℝ)≤minorWeight p (1769/1875 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1769/1875:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1416834057/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight15Corner3.range
    (RatInterval.point (1769/1875:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight15 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1416834057/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight15Corner0Sound p hp) (minor300Cell5Weight15Corner1Sound p hp) (minor300Cell5Weight15Corner2Sound p hp) (minor300Cell5Weight15Corner3Sound p hp)

private def minor300Cell5Weight16Corner0 : MinorBoxPowers := ⟨⟨(8293514900832,8295567813205),(8293514900832,8295567813205)⟩,⟨(8293514900832,8295567813205),(8293514900832,8295567813205)⟩,⟨(8386352635773,8388305012815),(8386352635773,8388305012815)⟩,⟨(8809795841462,8814157798362),(8809795841462,8814157798362)⟩,⟨(46061673581305,46080141847207),(46080322983093,46098803623909)⟩⟩
private theorem minor300Cell5Weight16Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (99721751/625000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (1769/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (1769/1875:ℚ))
  have h0 : (((99721751/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (1769/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight16Corner1 : MinorBoxPowers := ⟨⟨(8293514900832,8295567813205),(8293514900832,8295567813205)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(8386352635773,8388305012815),(8386352635773,8388305012815)⟩,⟨(9963137594392,9963281323479),(9963137594392,9963281323479)⟩,⟨(57771907200987,57798506702768),(57794778323808,57821394362468)⟩⟩
private theorem minor300Cell5Weight16Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (99721751/625000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (1769/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (1769/1875:ℚ))
  have h0 : (((99721751/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (1769/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight16Corner2 : MinorBoxPowers := ⟨⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(8293514900832,8295567813205),(8293514900832,8295567813205)⟩,⟨(8386352635773,8388305012815),(8386352635773,8388305012815)⟩,⟨(9963137594392,9963281323479),(9963137594392,9963281323479)⟩,⟨(57771907200987,57798506702768),(57794778323808,57821394362468)⟩⟩
private theorem minor300Cell5Weight16Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (99721751/625000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (1769/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (1769/1875:ℚ))
  have h0 : (((99721751/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (1769/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight16Corner3 : MinorBoxPowers := ⟨⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(11924047931148,11926827460072),(11924047931148,11926827460072)⟩,⟨(8386352635773,8388305012815),(8386352635773,8388305012815)⟩,⟨(11262218921155,11267470042568),(11262218921155,11267470042568)⟩,⟨(70521660039864,70557822520106),(70549087312684,70585271060630)⟩⟩
private theorem minor300Cell5Weight16Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (99721751/625000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (1769/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (1769/1875:ℚ))
  have h0 : (((99721751/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (1769/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight16 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (99721751/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight16Corner0Sound p hp) (minor300Cell5Weight16Corner1Sound p hp) (minor300Cell5Weight16Corner2Sound p hp) (minor300Cell5Weight16Corner3Sound p hp)

private theorem minor300Cell5Weight17First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (997/3750 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (997/3750 : ℝ)
  have h2 : (⟨(997/3750:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (997/3750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (9150713409/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67290956995509/10000000000000:ℚ), (33730543614949/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) (right:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67290956995509/10000000000000:ℚ), (33822050749039/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68636776135419/10000000000000:ℚ), (4329222495877/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(91023516483/5000000000000:ℚ), (9150713409/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) (right:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(731829072523/10000000000000:ℚ), (736449415157/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(33950163360131/5000000000000:ℚ), (68535730861509/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (33950163360131/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight17Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((997/3750 : ℝ)^p+(47/25 : ℝ)^p) (997/3750 : ℝ) := by
  let v0 : ℝ := (997/3750 : ℝ)
  have h0 : (⟨(997/3750:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (997/3750:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(91023516483/5000000000000:ℚ), (9150713409/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) (right:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(67290956995509/10000000000000:ℚ), (33730543614949/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) (right:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2698920161139/400000000000:ℚ), (33822050749039/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17205616027261/2500000000000:ℚ), (4329222495877/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(731829072523/10000000000000:ℚ), (736449415157/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(68086014693887/10000000000000:ℚ), (68535730861509/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (68086014693887/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight17Data : MinorBoxPowers := ⟨⟨(182047032966,183014268180),(182047032966,183014268180)⟩,⟨(182047032966,183014268180),(182047032966,183014268180)⟩,⟨(67290956995509,67461087229898),(67290956995509,67461087229898)⟩,⟨(663302520999,670369638838),(663302520999,670369638838)⟩,⟨(243033758115279,243237354731760),(244066165013190,244270898265861)⟩⟩

theorem minor300Cell5Weight17 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(6895849/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight17First p hp y hy)
  have boundY : minorWeight p (997/3750 : ℝ) y (47/25 : ℝ)≤minorWeight p (997/3750 : ℝ) (997/3750 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (997/3750 : ℝ) y,minorWeight_swap p (997/3750 : ℝ) (997/3750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(997/3750 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (997/3750:ℚ)) (RatInterval.point_contains (997/3750:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor300Cell5Weight17Data.range (RatInterval.point (997/3750:ℚ)) (RatInterval.point (997/3750:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((6895849/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight18First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (997/3750 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (997/3750 : ℝ)
  have h2 : (⟨(997/3750:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (997/3750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(67290956995509/10000000000000:ℚ), (48507584376493/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) (right:=powerIntervalFromScaled (53/25:ℚ) (96724011498078,97015168752986)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67290956995509/10000000000000:ℚ), (24253792188247/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68636776135419/10000000000000:ℚ), (4967176640153/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(91023516483/5000000000000:ℚ), (9150713409/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) (right:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(731829072523/10000000000000:ℚ), (736449415157/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(33950163360131/5000000000000:ℚ), (98611703730537/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (33950163360131/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight18Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((997/3750 : ℝ)^p+(0 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (997/3750 : ℝ)
  have h0 : (⟨(997/3750:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (997/3750:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(91023516483/5000000000000:ℚ), (9150713409/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) (right:=powerIntervalFromScaled (997/3750:ℚ) (182047032966,183014268180)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(91023516483/5000000000000:ℚ), (91507134091/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1485503789/80000000000:ℚ), (187406610619/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(67290956995509/10000000000000:ℚ), (33730543614949/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) (right:=powerIntervalFromScaled (47/25:ℚ) (67290956995509,67461087229898)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(135254823560973/5000000000000:ℚ), (27146341501311/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-54255545407897/2000000000000:ℚ), (-270322240511327/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-270322240511327/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight18Data : MinorBoxPowers := ⟨⟨(182047032966,183014268180),(182047032966,183014268180)⟩,⟨(67290956995509,67461087229898),(67290956995509,67461087229898)⟩,⟨(0,2),(0,2)⟩,⟨(4915791582719,4929446694437),(4915791582719,4929446694437)⟩,⟨(241943366613671,242145764006657),(242968118917743,243171643307160)⟩⟩

theorem minor300Cell5Weight18 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(8149753/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight18First p hp y hy)
  have boundY : minorWeight p (997/3750 : ℝ) y (0 : ℝ)≤minorWeight p (997/3750 : ℝ) (47/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (997/3750 : ℝ) y,minorWeight_swap p (997/3750 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(997/3750 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (997/3750:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight18Data.range (RatInterval.point (997/3750:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((8149753/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight19Corner0 : MinorBoxPowers := ⟨⟨(8201367563691,8203518905881),(8201367563691,8203518905881)⟩,⟨(8201367563691,8203518905881),(8201367563691,8203518905881)⟩,⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(8743384844678,8747972489267),(8743384844678,8747972489267)⟩,⟨(100438281659707,100499111709771),(100567739560790,100628682035317)⟩⟩
private theorem minor300Cell5Weight19Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (17100001/250000000 : ℝ)≤minorWeight p (1756/1875 : ℝ) (1756/1875 : ℝ) (2486/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1756/1875:ℚ))
    (RatInterval.point_contains (1756/1875:ℚ)) (RatInterval.point_contains (2486/1875:ℚ))
  have h0 : (((17100001/250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight19Corner0.range
    (RatInterval.point (1756/1875:ℚ)) (RatInterval.point (1756/1875:ℚ))
    (RatInterval.point (2486/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight19Corner1 : MinorBoxPowers := ⟨⟨(8201367563691,8203518905881),(8201367563691,8203518905881)⟩,⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(12471065309565,12481869738602),(12471065309565,12481869738602)⟩,⟨(172437687547599,172566601042278),(172725522895620,172854727236597)⟩⟩
private theorem minor300Cell5Weight19Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (17100001/250000000 : ℝ)≤minorWeight p (1756/1875 : ℝ) (2486/1875 : ℝ) (2486/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1756/1875:ℚ))
    (RatInterval.point_contains (2486/1875:ℚ)) (RatInterval.point_contains (2486/1875:ℚ))
  have h0 : (((17100001/250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight19Corner1.range
    (RatInterval.point (1756/1875:ℚ)) (RatInterval.point (2486/1875:ℚ))
    (RatInterval.point (2486/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight19Corner2 : MinorBoxPowers := ⟨⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(8201367563691,8203518905881),(8201367563691,8203518905881)⟩,⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(12471065309565,12481869738602),(12471065309565,12481869738602)⟩,⟨(172437687547599,172566601042278),(172725522895620,172854727236597)⟩⟩
private theorem minor300Cell5Weight19Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (17100001/250000000 : ℝ)≤minorWeight p (2486/1875 : ℝ) (1756/1875 : ℝ) (2486/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2486/1875:ℚ))
    (RatInterval.point_contains (1756/1875:ℚ)) (RatInterval.point_contains (2486/1875:ℚ))
  have h0 : (((17100001/250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight19Corner2.range
    (RatInterval.point (2486/1875:ℚ)) (RatInterval.point (1756/1875:ℚ))
    (RatInterval.point (2486/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight19Corner3 : MinorBoxPowers := ⟨⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(23439565331661,23466026305380),(23439565331661,23466026305380)⟩,⟨(17778687592619,17818851044423),(17778687592619,17818851044423)⟩,⟨(259211696403900,259433233664160),(259700234426873,259922317667487)⟩⟩
private theorem minor300Cell5Weight19Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (17100001/250000000 : ℝ)≤minorWeight p (2486/1875 : ℝ) (2486/1875 : ℝ) (2486/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2486/1875:ℚ))
    (RatInterval.point_contains (2486/1875:ℚ)) (RatInterval.point_contains (2486/1875:ℚ))
  have h0 : (((17100001/250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight19Corner3.range
    (RatInterval.point (2486/1875:ℚ)) (RatInterval.point (2486/1875:ℚ))
    (RatInterval.point (2486/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight19 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (17100001/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight19Corner0Sound p hp) (minor300Cell5Weight19Corner1Sound p hp) (minor300Cell5Weight19Corner2Sound p hp) (minor300Cell5Weight19Corner3Sound p hp)

private def minor300Cell5Weight20Corner0 : MinorBoxPowers := ⟨⟨(4671127232149,4675832762632),(4671127232149,4675832762632)⟩,⟨(7899736398118,7902200284785),(7899736398118,7902200284785)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(7134889887098,7144304902801),(7134889887098,7144304902801)⟩,⟨(46180031917063,46198578753903),(46213218768523,46231787650416)⟩⟩
private theorem minor300Cell5Weight20Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (10600281/78125000 : ℝ)≤minorWeight p (5831/7500 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (5831/7500:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10600281/78125000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight20Corner0.range
    (RatInterval.point (5831/7500:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight20Corner1 : MinorBoxPowers := ⟨⟨(4671127232149,4675832762632),(4671127232149,4675832762632)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(8321860053341,8327833758327),(8321860053341,8327833758327)⟩,⟨(61006414921394,61035376303109),(61047432102986,61076423730375)⟩⟩
private theorem minor300Cell5Weight20Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (10600281/78125000 : ℝ)≤minorWeight p (5831/7500 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (5831/7500:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10600281/78125000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight20Corner1.range
    (RatInterval.point (5831/7500:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight20Corner2 : MinorBoxPowers := ⟨⟨(8842409013824,8843848077896),(8842409013824,8843848077896)⟩,⟨(7899736398118,7902200284785),(7899736398118,7902200284785)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(8855980242998,8860184099397),(8855980242998,8860184099397)⟩,⟨(59737317597998,59765346762893),(59762949261875,59790997184973)⟩⟩
private theorem minor300Cell5Weight20Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (10600281/78125000 : ℝ)≤minorWeight p (7201/7500 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (7201/7500:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10600281/78125000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight20Corner2.range
    (RatInterval.point (7201/7500:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight20Corner3 : MinorBoxPowers := ⟨⟨(8842409013824,8843848077896),(8842409013824,8843848077896)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(10327966296483,10329273385238),(10327966296483,10329273385238)⟩,⟨(76044981524688,76085482010135),(76077490393177,76118016730732)⟩⟩
private theorem minor300Cell5Weight20Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (10600281/78125000 : ℝ)≤minorWeight p (7201/7500 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (7201/7500:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((10600281/78125000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight20Corner3.range
    (RatInterval.point (7201/7500:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight20 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (10600281/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight20Corner0Sound p hp) (minor300Cell5Weight20Corner1Sound p hp) (minor300Cell5Weight20Corner2Sound p hp) (minor300Cell5Weight20Corner3Sound p hp)

private def minor300Cell5Weight21Corner0 : MinorBoxPowers := ⟨⟨(7899736398118,7902200284785),(7899736398118,7902200284785)⟩,⟨(7899736398118,7902200284785),(7899736398118,7902200284785)⟩,⟨(8842409013824,8843848077896),(8842409013824,8843848077896)⟩,⟨(8524291029906,8529609223144),(8524291029906,8529609223144)⟩,⟨(45045810547459,45063607749654),(45065235743618,45083045721806)⟩⟩
private theorem minor300Cell5Weight21Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1522599921/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (7201/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (7201/7500:ℚ))
  have h0 : (((1522599921/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (7201/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight21Corner1 : MinorBoxPowers := ⟨⟨(7899736398118,7902200284785),(7899736398118,7902200284785)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(8842409013824,8843848077896),(8842409013824,8843848077896)⟩,⟨(9942403895133,9942628233292),(9942403895133,9942628233292)⟩,⟨(59737317597998,59765346762893),(59762949261875,59790997184973)⟩⟩
private theorem minor300Cell5Weight21Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1522599921/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (7201/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (7201/7500:ℚ))
  have h0 : (((1522599921/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (7201/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight21Corner2 : MinorBoxPowers := ⟨⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(7899736398118,7902200284785),(7899736398118,7902200284785)⟩,⟨(8842409013824,8843848077896),(8842409013824,8843848077896)⟩,⟨(9942403895133,9942628233292),(9942403895133,9942628233292)⟩,⟨(59737317597998,59765346762893),(59762949261875,59790997184973)⟩⟩
private theorem minor300Cell5Weight21Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1522599921/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (7201/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (7201/7500:ℚ))
  have h0 : (((1522599921/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (7201/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight21Corner3 : MinorBoxPowers := ⟨⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(12440950497758,12444549969451),(12440950497758,12444549969451)⟩,⟨(8842409013824,8843848077896),(8842409013824,8843848077896)⟩,⟨(11589728626395,11596435981266),(11589728626395,11596435981266)⟩,⟨(76044981524688,76085482010135),(76077490393177,76118016730732)⟩⟩
private theorem minor300Cell5Weight21Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1522599921/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (7201/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (7201/7500:ℚ))
  have h0 : (((1522599921/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (7201/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight21 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1522599921/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight21Corner0Sound p hp) (minor300Cell5Weight21Corner1Sound p hp) (minor300Cell5Weight21Corner2Sound p hp) (minor300Cell5Weight21Corner3Sound p hp)

private theorem minor300Cell5Weight22First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (4463/15000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (4463/15000 : ℝ)
  have h2 : (⟨(4463/15000:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4463/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (64271376987/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12820017423929/2000000000000:ℚ), (32129007581163/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) (right:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12820017423929/2000000000000:ℚ), (32257550335137/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65382088862037/10000000000000:ℚ), (66063463086361/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(255841939313/10000000000000:ℚ), (64271376987/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) (right:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(514242298019/5000000000000:ℚ), (1034512083983/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32173788389027/5000000000000:ℚ), (65034978490323/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32173788389027/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight22Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4463/15000 : ℝ)^p+(37/20 : ℝ)^p) (4463/15000 : ℝ) := by
  let v0 : ℝ := (4463/15000 : ℝ)
  have h0 : (⟨(4463/15000:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4463/15000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(255841939313/10000000000000:ℚ), (64271376987/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) (right:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12820017423929/2000000000000:ℚ), (32129007581163/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) (right:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32177964529479/5000000000000:ℚ), (32257550335137/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65643047640137/10000000000000:ℚ), (66063463086361/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(514242298019/5000000000000:ℚ), (1034512083983/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(32304267778077/5000000000000:ℚ), (65034978490323/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (32304267778077/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight22Data : MinorBoxPowers := ⟨⟨(255841939313,257085507948),(255841939313,257085507948)⟩,⟨(255841939313,257085507948),(255841939313,257085507948)⟩,⟨(64100087119645,64258015162326),(64100087119645,64258015162326)⟩,⟨(835220154616,843359382106),(835220154616,843359382106)⟩,⟨(225065110466931,225249113370274),(225998420521570,226183432112198)⟩⟩

theorem minor300Cell5Weight22 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(9367949/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight22First p hp y hy)
  have boundY : minorWeight p (4463/15000 : ℝ) y (37/20 : ℝ)≤minorWeight p (4463/15000 : ℝ) (4463/15000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (4463/15000 : ℝ) y,minorWeight_swap p (4463/15000 : ℝ) (4463/15000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4463/15000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (4463/15000:ℚ)) (RatInterval.point_contains (4463/15000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor300Cell5Weight22Data.range (RatInterval.point (4463/15000:ℚ)) (RatInterval.point (4463/15000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((9367949/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight23First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (4463/15000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (4463/15000 : ℝ)
  have h2 : (⟨(4463/15000:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4463/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12820017423929/2000000000000:ℚ), (50613212917811/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) (right:=powerIntervalFromScaled (43/20:ℚ) (100916957558413,101226425835622)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12820017423929/2000000000000:ℚ), (12653303229453/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65382088862037/10000000000000:ℚ), (103655860055679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(255841939313/10000000000000:ℚ), (64271376987/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) (right:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(514242298019/5000000000000:ℚ), (1034512083983/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32173788389027/5000000000000:ℚ), (102627375459641/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32173788389027/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight23Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4463/15000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (4463/15000 : ℝ)
  have h0 : (⟨(4463/15000:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4463/15000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(255841939313/10000000000000:ℚ), (64271376987/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) (right:=powerIntervalFromScaled (4463/15000:ℚ) (255841939313,257085507948)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(255841939313/10000000000000:ℚ), (5141710159/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(260958778099/10000000000000:ℚ), (263255560141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12820017423929/2000000000000:ℚ), (32129007581163/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) (right:=powerIntervalFromScaled (37/20:ℚ) (64100087119645,64258015162326)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(64420587555243/2500000000000:ℚ), (646435632533/25000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-258313294235101/10000000000000:ℚ), (-257419094660831/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-257419094660831/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight23Data : MinorBoxPowers := ⟨⟨(255841939313,257085507948),(255841939313,257085507948)⟩,⟨(64100087119645,64258015162326),(64100087119645,64258015162326)⟩,⟨(0,2),(0,2)⟩,⟨(5426056763633,5439030614375),(5426056763633,5439030614375)⟩,⟨(223579803872867,223762203609854),(224503421470752,224686817811090)⟩⟩

theorem minor300Cell5Weight23 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(60817553/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight23First p hp y hy)
  have boundY : minorWeight p (4463/15000 : ℝ) y (0 : ℝ)≤minorWeight p (4463/15000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (4463/15000 : ℝ) y,minorWeight_swap p (4463/15000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(4463/15000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (4463/15000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight23Data.range (RatInterval.point (4463/15000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((60817553/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell5CertifiedGain0 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 0 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 0 r j:ℝ)≤g := by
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
    have hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6331/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6331/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((442617929/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1844069/10000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((442617929/2000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1844069/10000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6331/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((442617929/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1844069/10000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((442617929/2000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1844069/10000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6331/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2461007/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(4452331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(1373/15000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(1373/15000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((29822011/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(26976249/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(1373/15000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(1373/15000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((29822011/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(26976249/2500000000 : ℝ) :=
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
    have hz : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((442617929/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1844069/10000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((442617929/2000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1844069/10000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6331/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(6331/7500:ℚ), (6701/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6331/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1942377963/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1618497017/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(1373/15000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(1373/15000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((29822011/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(26976249/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2461007/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(4452331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(1373/15000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(1373/15000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((29822011/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(26976249/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(1373/15000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(1373/15000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((29822011/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(26976249/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(1373/15000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(1373/15000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((29822011/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(26976249/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1373/15000:ℚ), (2563/15000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1373/15000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2461007/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(4452331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4037/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((119604033/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(119604033/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4037/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((119604033/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(119604033/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4037/3750:ℚ), (4447/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4037/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((119604033/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((119604033/1250000000:ℚ):ℚ):ℝ)≤(119604033/1250000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain1 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 1 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 1 r j:ℝ)≤g := by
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
    have hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3103/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232118039/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232118039/1250000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3103/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232118039/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232118039/1250000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2107259203/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(219485651/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2107259203/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(219485651/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3103/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232118039/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232118039/1250000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2107259203/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(219485651/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2107259203/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(219485651/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3103/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232118039/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232118039/1250000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((3755457/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(13588371/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(449/7500 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(449/7500 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((75402617/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(68207331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(449/7500 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(449/7500 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((75402617/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(68207331/5000000000 : ℝ) :=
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
    have hz : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2107259203/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(219485651/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2107259203/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(219485651/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3103/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232118039/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232118039/1250000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(3103/3750:ℚ), (3413/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3103/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232118039/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232118039/1250000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(773654481/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(449/7500 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(449/7500 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((75402617/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(68207331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((3755457/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(13588371/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(449/7500 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(449/7500 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((75402617/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(68207331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(449/7500 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(449/7500 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((75402617/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(68207331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(449/7500 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(449/7500 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((75402617/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(68207331/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(449/7500:ℚ), (1519/7500:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(449/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((3755457/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(13588371/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1931/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((212987091/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(212987091/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1931/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((212987091/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(212987091/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1931/1875:ℚ), (2311/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1931/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((212987091/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((212987091/2500000000:ℚ):ℚ):ℝ)≤(212987091/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain2 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 2 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 2 r j:ℝ)≤g := by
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
    have hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2027/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2027/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((502001967/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1673183493/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((502001967/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1673183493/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2027/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((502001967/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1673183493/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((502001967/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1673183493/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2027/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((21805259/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(9862247/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(141/5000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(141/5000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((37199321/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(1682479/100000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(141/5000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(141/5000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((37199321/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(1682479/100000000 : ℝ) :=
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
    have hz : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((502001967/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1673183493/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((502001967/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1673183493/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2027/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(2027/2500:ℚ), (2317/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2027/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1776384393/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1480181971/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(141/5000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(141/5000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((37199321/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(1682479/100000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((21805259/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(9862247/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(141/5000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(141/5000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((37199321/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(1682479/100000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(141/5000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(141/5000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((37199321/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(1682479/100000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(141/5000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(141/5000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((37199321/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(1682479/100000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(141/5000:ℚ), (1171/5000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(141/5000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((21805259/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(9862247/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1229/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((152368369/2000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(152368369/2000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1229/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((152368369/2000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(152368369/2000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1229/1250:ℚ), (1599/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1229/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((152368369/2000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((152368369/2000000000:ℚ):ℚ):ℝ)≤(152368369/2000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell5Weight24Corner0 : MinorBoxPowers := ⟨⟨(7026816546956,7030096970578),(7026816546956,7030096970578)⟩,⟨(7026816546956,7030096970578),(7026816546956,7030096970578)⟩,⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(7874400051220,7881753992327),(7874400051220,7881753992327)⟩,⟨(101416402937996,101478083494439),(101583454233665,101645280294731)⟩⟩
private theorem minor300Cell5Weight24Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (154101479/2500000000 : ℝ)≤minorWeight p (3337/3750 : ℝ) (3337/3750 : ℝ) (5147/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (3337/3750:ℚ))
    (RatInterval.point_contains (3337/3750:ℚ)) (RatInterval.point_contains (5147/3750:ℚ))
  have h0 : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight24Corner0.range
    (RatInterval.point (3337/3750:ℚ)) (RatInterval.point (3337/3750:ℚ))
    (RatInterval.point (5147/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight24Corner1 : MinorBoxPowers := ⟨⟨(7026816546956,7030096970578),(7026816546956,7030096970578)⟩,⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(12262663084820,12272475890584),(12262663084820,12272475890584)⟩,⟨(193772794411037,193923594791209),(194152010581659,194303205780775)⟩⟩
private theorem minor300Cell5Weight24Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (154101479/2500000000 : ℝ)≤minorWeight p (3337/3750 : ℝ) (5147/3750 : ℝ) (5147/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (3337/3750:ℚ))
    (RatInterval.point_contains (5147/3750:ℚ)) (RatInterval.point_contains (5147/3750:ℚ))
  have h0 : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight24Corner1.range
    (RatInterval.point (3337/3750:ℚ)) (RatInterval.point (5147/3750:ℚ))
    (RatInterval.point (5147/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight24Corner2 : MinorBoxPowers := ⟨⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(7026816546956,7030096970578),(7026816546956,7030096970578)⟩,⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(12262663084820,12272475890584),(12262663084820,12272475890584)⟩,⟨(193772794411037,193923594791209),(194152010581659,194303205780775)⟩⟩
private theorem minor300Cell5Weight24Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (154101479/2500000000 : ℝ)≤minorWeight p (5147/3750 : ℝ) (3337/3750 : ℝ) (5147/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (5147/3750:ℚ))
    (RatInterval.point_contains (3337/3750:ℚ)) (RatInterval.point_contains (5147/3750:ℚ))
  have h0 : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight24Corner2.range
    (RatInterval.point (5147/3750:ℚ)) (RatInterval.point (3337/3750:ℚ))
    (RatInterval.point (5147/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight24Corner3 : MinorBoxPowers := ⟨⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(26020711021522,26053690587664),(26020711021522,26053690587664)⟩,⟨(19078609415904,19127001867472),(19078609415904,19127001867472)⟩,⟨(308582119474146,308859983545506),(309235105898655,309513729666837)⟩⟩
private theorem minor300Cell5Weight24Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (154101479/2500000000 : ℝ)≤minorWeight p (5147/3750 : ℝ) (5147/3750 : ℝ) (5147/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (5147/3750:ℚ))
    (RatInterval.point_contains (5147/3750:ℚ)) (RatInterval.point_contains (5147/3750:ℚ))
  have h0 : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight24Corner3.range
    (RatInterval.point (5147/3750:ℚ)) (RatInterval.point (5147/3750:ℚ))
    (RatInterval.point (5147/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight24 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (154101479/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight24Corner0Sound p hp) (minor300Cell5Weight24Corner1Sound p hp) (minor300Cell5Weight24Corner2Sound p hp) (minor300Cell5Weight24Corner3Sound p hp)

private def minor300Cell5Weight25Corner0 : MinorBoxPowers := ⟨⟨(4374838283324,4379624956650),(4374838283324,4379624956650)⟩,⟨(7518672538717,7521509438250),(7518672538717,7521509438250)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(6862452979702,6872553576641),(6862452979702,6872553576641)⟩,⟨(45732044317534,45750294184135),(45769176767085,45787451205075)⟩⟩
private theorem minor300Cell5Weight25Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (161870881/1250000000 : ℝ)≤minorWeight p (951/1250 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (951/1250:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((161870881/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight25Corner0.range
    (RatInterval.point (951/1250:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight25Corner1 : MinorBoxPowers := ⟨⟨(4374838283324,4379624956650),(4374838283324,4379624956650)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(8255544636602,8261728937146),(8255544636602,8261728937146)⟩,⟨(63671891726441,63702833445487),(63720023825861,63751001578192)⟩⟩
private theorem minor300Cell5Weight25Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (161870881/1250000000 : ℝ)≤minorWeight p (951/1250 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (951/1250:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((161870881/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight25Corner1.range
    (RatInterval.point (951/1250:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight25Corner2 : MinorBoxPowers := ⟨⟨(9314773274122,9315647911149),(9314773274122,9315647911149)⟩,⟨(7518672538717,7521509438250),(7518672538717,7521509438250)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(8863788245791,8867965280696),(8863788245791,8867965280696)⟩,⟨(61880672922949,61910280534389),(61909031556870,61938660184877)⟩⟩
private theorem minor300Cell5Weight25Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (161870881/1250000000 : ℝ)≤minorWeight p (1221/1250 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1221/1250:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((161870881/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight25Corner2.range
    (RatInterval.point (1221/1250:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight25Corner3 : MinorBoxPowers := ⟨⟨(9314773274122,9315647911149),(9314773274122,9315647911149)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(10660480788704,10663154957707),(10660480788704,10663154957707)⟩,⟨(81911708250285,81956931786922),(81949782336439,81995036894227)⟩⟩
private theorem minor300Cell5Weight25Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (161870881/1250000000 : ℝ)≤minorWeight p (1221/1250 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1221/1250:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((161870881/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight25Corner3.range
    (RatInterval.point (1221/1250:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight25 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (161870881/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight25Corner0Sound p hp) (minor300Cell5Weight25Corner1Sound p hp) (minor300Cell5Weight25Corner2Sound p hp) (minor300Cell5Weight25Corner3Sound p hp)

private def minor300Cell5Weight26Corner0 : MinorBoxPowers := ⟨⟨(7518672538717,7521509438250),(7518672538717,7521509438250)⟩,⟨(7518672538717,7521509438250),(7518672538717,7521509438250)⟩,⟨(9314773274122,9315647911149),(9314773274122,9315647911149)⟩,⟨(8243597359753,8249819380819),(8243597359753,8249819380819)⟩,⟨(44165300693509,44182521107251),(44185122566407,44202355914320)⟩⟩
private theorem minor300Cell5Weight26Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (90874599/625000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (1221/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (1221/1250:ℚ))
  have h0 : (((90874599/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (1221/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight26Corner1 : MinorBoxPowers := ⟨⟨(7518672538717,7521509438250),(7518672538717,7521509438250)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(9314773274122,9315647911149),(9314773274122,9315647911149)⟩,⟨(9917064083486,9917386710000),(9917064083486,9917386710000)⟩,⟨(61880672922949,61910280534389),(61909031556870,61938660184877)⟩⟩
private theorem minor300Cell5Weight26Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (90874599/625000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (1221/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (1221/1250:ℚ))
  have h0 : (((90874599/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (1221/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight26Corner2 : MinorBoxPowers := ⟨⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(7518672538717,7521509438250),(7518672538717,7521509438250)⟩,⟨(9314773274122,9315647911149),(9314773274122,9315647911149)⟩,⟨(9917064083486,9917386710000),(9917064083486,9917386710000)⟩,⟨(61880672922949,61910280534389),(61909031556870,61938660184877)⟩⟩
private theorem minor300Cell5Weight26Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (90874599/625000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (1221/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (1221/1250:ℚ))
  have h0 : (((90874599/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (1221/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight26Corner3 : MinorBoxPowers := ⟨⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(12972629769524,12977102345746),(12972629769524,12977102345746)⟩,⟨(9314773274122,9315647911149),(9314773274122,9315647911149)⟩,⟨(11922025757842,11930247893493),(11922025757842,11930247893493)⟩,⟨(81911708250285,81956931786922),(81949782336439,81995036894227)⟩⟩
private theorem minor300Cell5Weight26Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (90874599/625000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (1221/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (1221/1250:ℚ))
  have h0 : (((90874599/625000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (1221/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight26 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (90874599/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight26Corner0Sound p hp) (minor300Cell5Weight26Corner1Sound p hp) (minor300Cell5Weight26Corner2Sound p hp) (minor300Cell5Weight26Corner3Sound p hp)

private theorem minor300Cell5Weight27First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (823/2500 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (823/2500 : ℝ)
  have h2 : (⟨(823/2500:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (823/2500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (697844519/20000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61012046377937/10000000000000:ℚ), (61158366513163/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) (right:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61012046377937/10000000000000:ℚ), (61507288772663/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12446457461099/2000000000000:ℚ), (62983463703207/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(173687482271/5000000000000:ℚ), (697844519/20000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) (right:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(698223678729/5000000000000:ℚ), (351015793057/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(60828224133267/10000000000000:ℚ), (61587016345749/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (60828224133267/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight27Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((823/2500 : ℝ)^p+(91/50 : ℝ)^p) (823/2500 : ℝ) := by
  let v0 : ℝ := (823/2500 : ℝ)
  have h0 : (⟨(823/2500:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (823/2500:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(173687482271/5000000000000:ℚ), (697844519/20000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) (right:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(61012046377937/10000000000000:ℚ), (61158366513163/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) (right:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61359421342479/10000000000000:ℚ), (61507288772663/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3911663110583/625000000000:ℚ), (62983463703207/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(698223678729/5000000000000:ℚ), (351015793057/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(611825465971/100000000000:ℚ), (61587016345749/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (611825465971/100000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight27Data : MinorBoxPowers := ⟨⟨(347374964542,348922259500),(347374964542,348922259500)⟩,⟨(347374964542,348922259500),(347374964542,348922259500)⟩,⟨(61012046377937,61158366513163),(61012046377937,61158366513163)⟩,⟨(1027442969535,1036616330162),(1027442969535,1036616330162)⟩,⟨(208432928268222,208599130361454),(209275878195481,209442974303990)⟩⟩

theorem minor300Cell5Weight27 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(49733809/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight27First p hp y hy)
  have boundY : minorWeight p (823/2500 : ℝ) y (91/50 : ℝ)≤minorWeight p (823/2500 : ℝ) (823/2500 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (823/2500 : ℝ) y,minorWeight_swap p (823/2500 : ℝ) (823/2500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(823/2500 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (823/2500:ℚ)) (RatInterval.point_contains (823/2500:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor300Cell5Weight27Data.range (RatInterval.point (823/2500:ℚ)) (RatInterval.point (823/2500:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((49733809/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight28First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (823/2500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (823/2500 : ℝ)
  have h2 : (⟨(823/2500:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (823/2500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(61012046377937/10000000000000:ℚ), (105558311982969/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) (right:=powerIntervalFromScaled (109/50:ℚ) (105229767460932,105558311982969)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61012046377937/10000000000000:ℚ), (105558311982971/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12446457461099/2000000000000:ℚ), (108091711470563/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(173687482271/5000000000000:ℚ), (697844519/20000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) (right:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(698223678729/5000000000000:ℚ), (351015793057/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(60828224133267/10000000000000:ℚ), (21339052822621/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (60828224133267/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight28Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((823/2500 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (823/2500 : ℝ)
  have h0 : (⟨(823/2500:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (823/2500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(173687482271/5000000000000:ℚ), (697844519/20000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) (right:=powerIntervalFromScaled (823/2500:ℚ) (347374964542,348922259500)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(173687482271/5000000000000:ℚ), (174461129751/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(44290307979/1250000000000:ℚ), (357296393731/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(61012046377937/10000000000000:ℚ), (61158366513163/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) (right:=powerIntervalFromScaled (91/50:ℚ) (61012046377937,61158366513163)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(122634213219653/5000000000000:ℚ), (30762658356121/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-15359184024071/625000000000:ℚ), (-9796445201823/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-9796445201823/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight28Data : MinorBoxPowers := ⟨⟨(347374964542,348922259500),(347374964542,348922259500)⟩,⟨(61012046377937,61158366513163),(61012046377937,61158366513163)⟩,⟨(0,2),(0,2)⟩,⟨(5918231697236,5930370664528),(5918231697236,5930370664528)⟩,⟨(206478424486921,206642557125953),(207309497777439,207474509776410)⟩⟩

theorem minor300Cell5Weight28 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(287215029/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight28First p hp y hy)
  have boundY : minorWeight p (823/2500 : ℝ) y (0 : ℝ)≤minorWeight p (823/2500 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (823/2500 : ℝ) y,minorWeight_swap p (823/2500 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(823/2500 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (823/2500:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight28Data.range (RatInterval.point (823/2500:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((287215029/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight29Corner0 : MinorBoxPowers := ⟨⟨(5970547089452,5974621612649),(5970547089452,5974621612649)⟩,⟨(5970547089452,5974621612649),(5970547089452,5974621612649)⟩,⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(7051895442257,7061523677457),(7051895442257,7061523677457)⟩,⟨(104185510256672,104249611996928),(104392599378970,104456882972143)⟩⟩
private theorem minor300Cell5Weight29Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (547036617/10000000000 : ℝ)≤minorWeight p (527/625 : ℝ) (527/625 : ℝ) (887/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (527/625:ℚ))
    (RatInterval.point_contains (527/625:ℚ)) (RatInterval.point_contains (887/625:ℚ))
  have h0 : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight29Corner0.range
    (RatInterval.point (527/625:ℚ)) (RatInterval.point (527/625:ℚ))
    (RatInterval.point (887/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight29Corner1 : MinorBoxPowers := ⟨⟨(5970547089452,5974621612649),(5970547089452,5974621612649)⟩,⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(12009742182989,12018370304485),(12009742182989,12018370304485)⟩,⟨(218876544331295,219053884787770),(219363969549335,219541833103804)⟩⟩
private theorem minor300Cell5Weight29Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (547036617/10000000000 : ℝ)≤minorWeight p (527/625 : ℝ) (887/625 : ℝ) (887/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (527/625:ℚ))
    (RatInterval.point_contains (887/625:ℚ)) (RatInterval.point_contains (887/625:ℚ))
  have h0 : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight29Corner1.range
    (RatInterval.point (527/625:ℚ)) (RatInterval.point (887/625:ℚ))
    (RatInterval.point (887/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight29Corner2 : MinorBoxPowers := ⟨⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(5970547089452,5974621612649),(5970547089452,5974621612649)⟩,⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(12009742182989,12018370304485),(12009742182989,12018370304485)⟩,⟨(218876544331295,219053884787770),(219363969549335,219541833103804)⟩⟩
private theorem minor300Cell5Weight29Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (547036617/10000000000 : ℝ)≤minorWeight p (887/625 : ℝ) (527/625 : ℝ) (887/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (887/625:ℚ))
    (RatInterval.point_contains (527/625:ℚ)) (RatInterval.point_contains (887/625:ℚ))
  have h0 : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight29Corner2.range
    (RatInterval.point (887/625:ℚ)) (RatInterval.point (527/625:ℚ))
    (RatInterval.point (887/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight29Corner3 : MinorBoxPowers := ⟨⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(28785360944206,28825699433859),(28785360944206,28825699433859)⟩,⟨(20425323753056,20482610095170),(20425323753056,20482610095170)⟩,⟨(365220456975456,365565488561630),(366074992461677,366421056093589)⟩⟩
private theorem minor300Cell5Weight29Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (547036617/10000000000 : ℝ)≤minorWeight p (887/625 : ℝ) (887/625 : ℝ) (887/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (887/625:ℚ))
    (RatInterval.point_contains (887/625:ℚ)) (RatInterval.point_contains (887/625:ℚ))
  have h0 : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight29Corner3.range
    (RatInterval.point (887/625:ℚ)) (RatInterval.point (887/625:ℚ))
    (RatInterval.point (887/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight29 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (547036617/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight29Corner0Sound p hp) (minor300Cell5Weight29Corner1Sound p hp) (minor300Cell5Weight29Corner2Sound p hp) (minor300Cell5Weight29Corner3Sound p hp)

private def minor300Cell5Weight30Corner0 : MinorBoxPowers := ⟨⟨(4091399573854,4096239041648),(4091399573854,4096239041648)⟩,⟨(7150112232351,7153285628798),(7150112232351,7153285628798)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(6595339643032,6606071506331),(6595339643032,6606071506331)⟩,⟨(45409207496942,45427244069440),(45450267305575,45468330972389)⟩⟩
private theorem minor300Cell5Weight30Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (614199543/5000000000 : ℝ)≤minorWeight p (5581/7500 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (5581/7500:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((614199543/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight30Corner0.range
    (RatInterval.point (5581/7500:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight30Corner1 : MinorBoxPowers := ⟨⟨(4091399573854,4096239041648),(4091399573854,4096239041648)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(8184145655610,8190554376010),(8184145655610,8190554376010)⟩,⟨(66535542855061,66568644779681),(66591340679966,66624485022022)⟩⟩
private theorem minor300Cell5Weight30Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (614199543/5000000000 : ℝ)≤minorWeight p (5581/7500 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (5581/7500:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((614199543/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight30Corner1.range
    (RatInterval.point (5581/7500:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight30Corner2 : MinorBoxPowers := ⟨⟨(9803735354011,9803992402265),(9803735354011,9803992402265)⟩,⟨(7150112232351,7153285628798),(7150112232351,7153285628798)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(8866490791730,8870658536803),(8866490791730,8870658536803)⟩,⟨(64209163995421,64240508474674),(64240220266143,64271588062580)⟩⟩
private theorem minor300Cell5Weight30Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (614199543/5000000000 : ℝ)≤minorWeight p (7451/7500 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (7451/7500:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((614199543/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight30Corner2.range
    (RatInterval.point (7451/7500:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight30Corner3 : MinorBoxPowers := ⟨⟨(9803735354011,9803992402265),(9803735354011,9803992402265)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(10998308302757,11002413222239),(10998308302757,11002413222239)⟩,⟨(88137754027752,88188110536717),(88181906529531,88232299861907)⟩⟩
private theorem minor300Cell5Weight30Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (614199543/5000000000 : ℝ)≤minorWeight p (7451/7500 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (7451/7500:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((614199543/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight30Corner3.range
    (RatInterval.point (7451/7500:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight30 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (614199543/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight30Corner0Sound p hp) (minor300Cell5Weight30Corner1Sound p hp) (minor300Cell5Weight30Corner2Sound p hp) (minor300Cell5Weight30Corner3Sound p hp)

private def minor300Cell5Weight31Corner0 : MinorBoxPowers := ⟨⟨(7150112232351,7153285628798),(7150112232351,7153285628798)⟩,⟨(7150112232351,7153285628798),(7150112232351,7153285628798)⟩,⟨(9803735354011,9803992402265),(9803735354011,9803992402265)⟩,⟨(7967711056739,7974785160226),(7967711056739,7974785160226)⟩,⟨(43416764253060,43433497951188),(43436617386434,43453363950028)⟩⟩
private theorem minor300Cell5Weight31Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (694706643/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (7451/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (7451/7500:ℚ))
  have h0 : (((694706643/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (7451/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight31Corner1 : MinorBoxPowers := ⟨⟨(7150112232351,7153285628798),(7150112232351,7153285628798)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(9803735354011,9803992402265),(9803735354011,9803992402265)⟩,⟨(9887118990006,9887557443063),(9887118990006,9887557443063)⟩,⟨(64209163995421,64240508474674),(64240220266143,64271588062580)⟩⟩
private theorem minor300Cell5Weight31Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (694706643/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (7451/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (7451/7500:ℚ))
  have h0 : (((694706643/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (7451/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight31Corner2 : MinorBoxPowers := ⟨⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(7150112232351,7153285628798),(7150112232351,7153285628798)⟩,⟨(9803735354011,9803992402265),(9803735354011,9803992402265)⟩,⟨(9887118990006,9887557443063),(9887118990006,9887557443063)⟩,⟨(64209163995421,64240508474674),(64240220266143,64271588062580)⟩⟩
private theorem minor300Cell5Weight31Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (694706643/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (7451/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (7451/7500:ℚ))
  have h0 : (((694706643/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (7451/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight31Corner3 : MinorBoxPowers := ⟨⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(13519296085838,13524696518771),(13519296085838,13524696518771)⟩,⟨(9803735354011,9803992402265),(9803735354011,9803992402265)⟩,⟨(12259112969894,12268909003656),(12259112969894,12268909003656)⟩,⟨(88137754027752,88188110536717),(88181906529531,88232299861907)⟩⟩
private theorem minor300Cell5Weight31Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (694706643/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (7451/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (7451/7500:ℚ))
  have h0 : (((694706643/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (7451/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight31 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (694706643/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight31Corner0Sound p hp) (minor300Cell5Weight31Corner1Sound p hp) (minor300Cell5Weight31Corner2Sound p hp) (minor300Cell5Weight31Corner3Sound p hp)

private theorem minor300Cell5Weight32First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (5413/15000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (5413/15000 : ℝ)
  have h2 : (⟨(5413/15000:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5413/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (460455048993/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1813285443741/312500000000:ℚ), (58160424232409/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) (right:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1813285443741/312500000000:ℚ), (29310439640701/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29592818441853/5000000000000:ℚ), (15006945096039/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(458581601377/10000000000000:ℚ), (460455048993/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) (right:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(368699607507/2000000000000:ℚ), (463217779287/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28666382883279/5000000000000:ℚ), (58184282346621/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28666382883279/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight32Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5413/15000 : ℝ)^p+(179/100 : ℝ)^p) (5413/15000 : ℝ) := by
  let v0 : ℝ := (5413/15000 : ℝ)
  have h0 : (⟨(5413/15000:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5413/15000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(458581601377/10000000000000:ℚ), (460455048993/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) (right:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1813285443741/312500000000:ℚ), (58160424232409/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) (right:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58483715801089/10000000000000:ℚ), (29310439640701/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5965339011711/1000000000000:ℚ), (15006945096039/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(368699607507/2000000000000:ℚ), (463217779287/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(28900259499981/5000000000000:ℚ), (58184282346621/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (28900259499981/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight32Data : MinorBoxPowers := ⟨⟨(458581601377,460455048993),(458581601377,460455048993)⟩,⟨(458581601377,460455048993),(458581601377,460455048993)⟩,⟨(58025134199712,58160424232409),(58025134199712,58160424232409)⟩,⟨(1240069942441,1250222777068),(1240069942441,1250222777068)⟩,⟨(193083792706295,193233876235139),(193844495315157,193995370331416)⟩⟩

theorem minor300Cell5Weight32 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(64750271/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight32First p hp y hy)
  have boundY : minorWeight p (5413/15000 : ℝ) y (179/100 : ℝ)≤minorWeight p (5413/15000 : ℝ) (5413/15000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (5413/15000 : ℝ) y,minorWeight_swap p (5413/15000 : ℝ) (5413/15000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5413/15000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (5413/15000:ℚ)) (RatInterval.point_contains (5413/15000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor300Cell5Weight32Data.range (RatInterval.point (5413/15000:ℚ)) (RatInterval.point (5413/15000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((64750271/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight33First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (5413/15000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (5413/15000 : ℝ)
  have h2 : (⟨(5413/15000:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5413/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1813285443741/312500000000:ℚ), (27503137768489/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) (right:=powerIntervalFromScaled (221/100:ℚ) (109664147410603,110012551073956)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1813285443741/312500000000:ℚ), (55006275536979/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29592818441853/5000000000000:ℚ), (112652852299733/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(458581601377/10000000000000:ℚ), (460455048993/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) (right:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(368699607507/2000000000000:ℚ), (463217779287/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28666382883279/5000000000000:ℚ), (55404677131099/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28666382883279/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight33Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5413/15000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (5413/15000 : ℝ)
  have h0 : (⟨(5413/15000:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5413/15000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(458581601377/10000000000000:ℚ), (460455048993/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) (right:=powerIntervalFromScaled (5413/15000:ℚ) (458581601377,460455048993)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(458581601377/10000000000000:ℚ), (92091009799/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(116938308351/2500000000000:ℚ), (471505970171/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1813285443741/312500000000:ℚ), (58160424232409/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) (right:=powerIntervalFromScaled (179/100:ℚ) (58025134199712,58160424232409)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(116630519741421/5000000000000:ℚ), (117018773555607/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-23356979387781/1000000000000:ℚ), (-232789533512671/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-232789533512671/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight33Data : MinorBoxPowers := ⟨⟨(458581601377,460455048993),(458581601377,460455048993)⟩,⟨(58025134199712,58160424232409),(58025134199712,58160424232409)⟩,⟨(0,2),(0,2)⟩,⟨(6392115212829,6403299198397),(6392115212829,6403299198397)⟩,⟨(190583294727833,190730782130935),(191329833530464,191478095125190)⟩⟩

theorem minor300Cell5Weight33 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(67196857/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight33First p hp y hy)
  have boundY : minorWeight p (5413/15000 : ℝ) y (0 : ℝ)≤minorWeight p (5413/15000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (5413/15000 : ℝ) y,minorWeight_swap p (5413/15000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(5413/15000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (5413/15000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight33Data.range (RatInterval.point (5413/15000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((67196857/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight34Corner0 : MinorBoxPowers := ⟨⟨(5026211500587,5030787159118),(5026211500587,5030787159118)⟩,⟨(5026211500587,5030787159118),(5026211500587,5030787159118)⟩,⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(6275750936801,6287182514679),(6275750936801,6287182514679)⟩,⟨(108775628480142,108843785961188),(109026565216071,109094945906765)⟩⟩
private theorem minor300Cell5Weight34Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (470410097/10000000000 : ℝ)≤minorWeight p (2987/3750 : ℝ) (2987/3750 : ℝ) (5497/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2987/3750:ℚ))
    (RatInterval.point_contains (2987/3750:ℚ)) (RatInterval.point_contains (5497/3750:ℚ))
  have h0 : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight34Corner0.range
    (RatInterval.point (2987/3750:ℚ)) (RatInterval.point (2987/3750:ℚ))
    (RatInterval.point (5497/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight34Corner1 : MinorBoxPowers := ⟨⟨(5026211500587,5030787159118),(5026211500587,5030787159118)⟩,⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(11712359457170,11719621512799),(11712359457170,11719621512799)⟩,⟨(248156478014679,248365725760096),(248771960231805,248981888827588)⟩⟩
private theorem minor300Cell5Weight34Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (470410097/10000000000 : ℝ)≤minorWeight p (2987/3750 : ℝ) (5497/3750 : ℝ) (5497/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2987/3750:ℚ))
    (RatInterval.point_contains (5497/3750:ℚ)) (RatInterval.point_contains (5497/3750:ℚ))
  have h0 : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight34Corner1.range
    (RatInterval.point (2987/3750:ℚ)) (RatInterval.point (5497/3750:ℚ))
    (RatInterval.point (5497/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight34Corner2 : MinorBoxPowers := ⟨⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(5026211500587,5030787159118),(5026211500587,5030787159118)⟩,⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(11712359457170,11719621512799),(11712359457170,11719621512799)⟩,⟨(248156478014679,248365725760096),(248771960231805,248981888827588)⟩⟩
private theorem minor300Cell5Weight34Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (470410097/10000000000 : ℝ)≤minorWeight p (5497/3750 : ℝ) (2987/3750 : ℝ) (5497/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (5497/3750:ℚ))
    (RatInterval.point_contains (2987/3750:ℚ)) (RatInterval.point_contains (5497/3750:ℚ))
  have h0 : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight34Corner2.range
    (RatInterval.point (5497/3750:ℚ)) (RatInterval.point (2987/3750:ℚ))
    (RatInterval.point (5497/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight34Corner3 : MinorBoxPowers := ⟨⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(31739881215249,31788473618607),(31739881215249,31788473618607)⟩,⟨(21818893237750,21885751965995),(21818893237750,21885751965995)⟩,⟨(429903978197940,430328533375884),(431002934460248,431428863996827)⟩⟩
private theorem minor300Cell5Weight34Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (470410097/10000000000 : ℝ)≤minorWeight p (5497/3750 : ℝ) (5497/3750 : ℝ) (5497/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (5497/3750:ℚ))
    (RatInterval.point_contains (5497/3750:ℚ)) (RatInterval.point_contains (5497/3750:ℚ))
  have h0 : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight34Corner3.range
    (RatInterval.point (5497/3750:ℚ)) (RatInterval.point (5497/3750:ℚ))
    (RatInterval.point (5497/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight34 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (470410097/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight34Corner0Sound p hp) (minor300Cell5Weight34Corner1Sound p hp) (minor300Cell5Weight34Corner2Sound p hp) (minor300Cell5Weight34Corner3Sound p hp)

private def minor300Cell5Weight35Corner0 : MinorBoxPowers := ⟨⟨(3820522917280,3825388577437),(3820522917280,3825388577437)⟩,⟨(6793844472238,6797319280736),(6793844472238,6797319280736)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(6333545121440,6344854770238),(6333545121440,6344854770238)⟩,⟨(45209587510241,45227492497719),(45254584251428,45272518879576)⟩⟩
private theorem minor300Cell5Weight35Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1163140137/10000000000 : ℝ)≤minorWeight p (1364/1875 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1364/1875:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1163140137/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight35Corner0.range
    (RatInterval.point (1364/1875:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight35Corner1 : MinorBoxPowers := ⟨⟨(3820522917280,3825388577437),(3820522917280,3825388577437)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(8107666344482,8114312761959),(8107666344482,8114312761959)⟩,⟨(69605417361460,69640870984147),(69669479857034,69704982939598)⟩⟩
private theorem minor300Cell5Weight35Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1163140137/10000000000 : ℝ)≤minorWeight p (1364/1875 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1364/1875:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1163140137/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight35Corner1.range
    (RatInterval.point (1364/1875:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight35Corner2 : MinorBoxPowers := ⟨⟨(10309169539198,10309585309602),(10309169539198,10309585309602)⟩,⟨(6793844472238,6797319280736),(6793844472238,6797319280736)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(8864087771342,8868263776805),(8864087771342,8868263776805)⟩,⟨(66728920774145,66762169756860),(66765618788977,66798895696059)⟩⟩
private theorem minor300Cell5Weight35Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1163140137/10000000000 : ℝ)≤minorWeight p (1894/1875 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1894/1875:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1163140137/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight35Corner2.range
    (RatInterval.point (1894/1875:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight35Corner3 : MinorBoxPowers := ⟨⟨(10309169539198,10309585309602),(10309169539198,10309585309602)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(11341452018424,11347052041199),(11341452018424,11347052041199)⟩,⟨(94737814349526,94793738256683),(94792006927509,94847977059990)⟩⟩
private theorem minor300Cell5Weight35Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1163140137/10000000000 : ℝ)≤minorWeight p (1894/1875 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1894/1875:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1163140137/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight35Corner3.range
    (RatInterval.point (1894/1875:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight35 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1163140137/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight35Corner0Sound p hp) (minor300Cell5Weight35Corner1Sound p hp) (minor300Cell5Weight35Corner2Sound p hp) (minor300Cell5Weight35Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell5CertifiedGain3 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 3 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 3 r j:ℝ)≤g := by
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
    have hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1489/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1489/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((478709147/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(99721751/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((478709147/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(99721751/625000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1489/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((478709147/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(99721751/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((478709147/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(99721751/625000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1489/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(47/25 : ℝ) := by norm_num
    have hPow : 0<(47/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((30493207/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(6895849/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((56309261/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8149753/400000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((56309261/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8149753/400000000 : ℝ) :=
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
    have hz : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((478709147/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(99721751/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((478709147/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(99721751/625000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1489/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(1489/1875:ℚ), (1769/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1489/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1700359791/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1416834057/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((56309261/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8149753/400000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(47/25 : ℝ) := by norm_num
    have hPow : 0<(47/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((30493207/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(6895849/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((56309261/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8149753/400000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((56309261/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8149753/400000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((56309261/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8149753/400000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (997/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(47/25 : ℝ) := by norm_num
    have hPow : 0<(47/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((30493207/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(6895849/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1756/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((17100001/250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((17100001/250000000:ℚ):ℚ):ℝ)≤(17100001/250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1756/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((17100001/250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((17100001/250000000:ℚ):ℚ):ℝ)≤(17100001/250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1756/1875:ℚ), (2486/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1756/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((17100001/250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((17100001/250000000:ℚ):ℚ):ℝ)≤(17100001/250000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain4 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 4 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 4 r j:ℝ)≤g := by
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
    have hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5831/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((814177677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((814177677/5000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5831/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((814177677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((814177677/5000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1827290691/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1522599921/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1827290691/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1522599921/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5831/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((814177677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((814177677/5000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1827290691/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1522599921/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1827290691/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1522599921/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5831/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((814177677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((814177677/5000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10356187/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(9367949/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((430293/16000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(60817553/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((430293/16000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(60817553/2500000000 : ℝ) :=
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
    have hz : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1827290691/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1522599921/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1827290691/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1522599921/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5831/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((814177677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((814177677/5000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(5831/7500:ℚ), (7201/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5831/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((814177677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((814177677/5000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(10600281/78125000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((430293/16000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(60817553/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10356187/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(9367949/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((430293/16000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(60817553/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((430293/16000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(60817553/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((430293/16000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(60817553/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (4463/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10356187/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(9367949/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3337/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((154101479/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(154101479/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3337/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((154101479/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(154101479/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3337/3750:ℚ), (5147/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3337/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((154101479/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((154101479/2500000000:ℚ):ℚ):ℝ)≤(154101479/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain5 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/2:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 5 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 5 r j:ℝ)≤g := by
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
    have hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(951/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(951/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1704058/9765625:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(90874599/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1704058/9765625:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(90874599/625000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(951/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1704058/9765625:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(90874599/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1704058/9765625:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(90874599/625000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(951/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((27490149/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(49733809/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((317513741/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(287215029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((317513741/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(287215029/10000000000 : ℝ) :=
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
    have hz : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1704058/9765625:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(90874599/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1704058/9765625:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(90874599/625000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(951/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(951/1250:ℚ), (1221/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(951/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1554105711/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(161870881/1250000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((317513741/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(287215029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((27490149/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(49733809/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((317513741/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(287215029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((317513741/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(287215029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((317513741/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(287215029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (823/2500:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((27490149/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(49733809/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(527/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((547036617/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(547036617/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(527/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((547036617/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(547036617/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(527/625:ℚ), (887/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(527/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((547036617/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((547036617/10000000000:ℚ):ℚ):ℝ)≤(547036617/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell5Weight36Corner0 : MinorBoxPowers := ⟨⟨(6793844472238,6797319280736),(6793844472238,6797319280736)⟩,⟨(6793844472238,6797319280736),(6793844472238,6797319280736)⟩,⟨(10309169539198,10309585309602),(10309169539198,10309585309602)⟩,⟨(7696628286898,7704503400569),(7696628286898,7704503400569)⟩,⟨(42796002965426,42812335598645),(42818018353632,42834365170432)⟩⟩
private theorem minor300Cell5Weight36Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (664273149/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (1894/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (1894/1875:ℚ))
  have h0 : (((664273149/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (1894/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight36Corner1 : MinorBoxPowers := ⟨⟨(6793844472238,6797319280736),(6793844472238,6797319280736)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(10309169539198,10309585309602),(10309169539198,10309585309602)⟩,⟨(9852569600622,9853141250930),(9852569600622,9853141250930)⟩,⟨(66728920774145,66762169756860),(66765618788977,66798895696059)⟩⟩
private theorem minor300Cell5Weight36Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (664273149/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (1894/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (1894/1875:ℚ))
  have h0 : (((664273149/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (1894/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight36Corner2 : MinorBoxPowers := ⟨⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(6793844472238,6797319280736),(6793844472238,6797319280736)⟩,⟨(10309169539198,10309585309602),(10309169539198,10309585309602)⟩,⟨(9852569600622,9853141250930),(9852569600622,9853141250930)⟩,⟨(66728920774145,66762169756860),(66765618788977,66798895696059)⟩⟩
private theorem minor300Cell5Weight36Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (664273149/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (1894/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (1894/1875:ℚ))
  have h0 : (((664273149/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (1894/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight36Corner3 : MinorBoxPowers := ⟨⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(14081159843997,14087544488348),(14081159843997,14087544488348)⟩,⟨(10309169539198,10309585309602),(10309169539198,10309585309602)⟩,⟨(12600992882109,12612422494195),(12600992882109,12612422494195)⟩,⟨(94737814349526,94793738256683),(94792006927509,94847977059990)⟩⟩
private theorem minor300Cell5Weight36Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (664273149/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (1894/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (1894/1875:ℚ))
  have h0 : (((664273149/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (1894/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight36 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (664273149/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight36Corner0Sound p hp) (minor300Cell5Weight36Corner1Sound p hp) (minor300Cell5Weight36Corner2Sound p hp) (minor300Cell5Weight36Corner3Sound p hp)

private theorem minor300Cell5Weight37First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (736/1875 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (736/1875 : ℝ)
  have h2 : (⟨(736/1875:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (736/1875:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (296809065807/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55137650574881/10000000000000:ℚ), (11052494389853/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) (right:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55137650574881/10000000000000:ℚ), (55856090080879/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28120201793189/5000000000000:ℚ), (57196636242821/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(591401829709/10000000000000:ℚ), (296809065807/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) (right:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(237743535543/1000000000000:ℚ), (477743872323/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53851684224763/10000000000000:ℚ), (54819200887391/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53851684224763/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight37Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((736/1875 : ℝ)^p+(44/25 : ℝ)^p) (736/1875 : ℝ) := by
  let v0 : ℝ := (736/1875 : ℝ)
  have h0 : (⟨(736/1875:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (736/1875:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(591401829709/10000000000000:ℚ), (296809065807/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) (right:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55137650574881/10000000000000:ℚ), (11052494389853/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) (right:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5572905240459/1000000000000:ℚ), (55856090080879/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56843633452681/10000000000000:ℚ), (57196636242821/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(237743535543/1000000000000:ℚ), (477743872323/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(27227457045533/5000000000000:ℚ), (54819200887391/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (27227457045533/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight37Data : MinorBoxPowers := ⟨⟨(591401829709,593618131614),(591401829709,593618131614)⟩,⟨(591401829709,593618131614),(591401829709,593618131614)⟩,⟨(55137650574881,55262471949265),(55137650574881,55262471949265)⟩,⟨(1473191344546,1484253720556),(1473191344546,1484253720556)⟩,⟨(178964688021105,179100227413669),(179650652820978,179786892244048)⟩⟩

theorem minor300Cell5Weight37 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(20733891/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight37First p hp y hy)
  have boundY : minorWeight p (736/1875 : ℝ) y (44/25 : ℝ)≤minorWeight p (736/1875 : ℝ) (736/1875 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (736/1875 : ℝ) y,minorWeight_swap p (736/1875 : ℝ) (736/1875 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(736/1875 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (736/1875:ℚ)) (RatInterval.point_contains (736/1875:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor300Cell5Weight37Data.range (RatInterval.point (736/1875:ℚ)) (RatInterval.point (736/1875:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((20733891/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight38First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (736/1875 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (736/1875 : ℝ)
  have h2 : (⟨(736/1875:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (736/1875:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55137650574881/10000000000000:ℚ), (28647716889249/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) (right:=powerIntervalFromScaled (56/25:ℚ) (114221804082083,114590867556996)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55137650574881/10000000000000:ℚ), (57295433778499/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28120201793189/5000000000000:ℚ), (58670524189183/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(591401829709/10000000000000:ℚ), (296809065807/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) (right:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(237743535543/1000000000000:ℚ), (477743872323/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53851684224763/10000000000000:ℚ), (14370451627867/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53851684224763/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight38Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((736/1875 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (736/1875 : ℝ)
  have h0 : (⟨(736/1875:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (736/1875:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(591401829709/10000000000000:ℚ), (296809065807/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) (right:=powerIntervalFromScaled (736/1875:ℚ) (591401829709,593618131614)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(591401829709/10000000000000:ℚ), (18550566613/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(603229866303/10000000000000:ℚ), (24314598671/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55137650574881/10000000000000:ℚ), (11052494389853/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) (right:=powerIntervalFromScaled (44/25:ℚ) (55137650574881,55262471949265)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(221653355311021/10000000000000:ℚ), (222376187123843/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-11088647862877/500000000000:ℚ), (-110522745172123/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-110522745172123/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight38Data : MinorBoxPowers := ⟨⟨(591401829709,593618131614),(591401829709,593618131614)⟩,⟨(55137650574881,55262471949265),(55137650574881,55262471949265)⟩,⟨(0,2),(0,2)⟩,⟨(6847539578378,6857676502846),(6847539578378,6857676502846)⟩,⟨(175839487901514,175971846794182),(176508943487786,176641982462534)⟩⟩

theorem minor300Cell5Weight38 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(97499097/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight38First p hp y hy)
  have boundY : minorWeight p (736/1875 : ℝ) y (0 : ℝ)≤minorWeight p (736/1875 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (736/1875 : ℝ) y,minorWeight_swap p (736/1875 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(736/1875 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (736/1875:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight38Data.range (RatInterval.point (736/1875:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((97499097/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight39Corner0 : MinorBoxPowers := ⟨⟨(4187470524107,4192294919893),(4187470524107,4192294919893)⟩,⟨(4187470524107,4192294919893),(4187470524107,4192294919893)⟩,⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(5545839945652,5558626060392),(5545839945652,5558626060392)⟩,⟨(115250254117146,115324218496492),(115550241589372,115624477377167)⟩⟩
private theorem minor300Cell5Weight39Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (401689611/10000000000 : ℝ)≤minorWeight p (1406/1875 : ℝ) (1406/1875 : ℝ) (2836/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1406/1875:ℚ))
    (RatInterval.point_contains (1406/1875:ℚ)) (RatInterval.point_contains (2836/1875:ℚ))
  have h0 : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight39Corner0.range
    (RatInterval.point (1406/1875:ℚ)) (RatInterval.point (1406/1875:ℚ))
    (RatInterval.point (2836/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight39Corner1 : MinorBoxPowers := ⟨⟨(4187470524107,4192294919893),(4187470524107,4192294919893)⟩,⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(11370584320557,11376313175853),(11370584320557,11376313175853)⟩,⟨(282054007896159,282301324616116),(282820725870950,283068916556855)⟩⟩
private theorem minor300Cell5Weight39Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (401689611/10000000000 : ℝ)≤minorWeight p (1406/1875 : ℝ) (2836/1875 : ℝ) (2836/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1406/1875:ℚ))
    (RatInterval.point_contains (2836/1875:ℚ)) (RatInterval.point_contains (2836/1875:ℚ))
  have h0 : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight39Corner1.range
    (RatInterval.point (1406/1875:ℚ)) (RatInterval.point (2836/1875:ℚ))
    (RatInterval.point (2836/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight39Corner2 : MinorBoxPowers := ⟨⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(4187470524107,4192294919893),(4187470524107,4192294919893)⟩,⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(11370584320557,11376313175853),(11370584320557,11376313175853)⟩,⟨(282054007896159,282301324616116),(282820725870950,283068916556855)⟩⟩
private theorem minor300Cell5Weight39Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (401689611/10000000000 : ℝ)≤minorWeight p (2836/1875 : ℝ) (1406/1875 : ℝ) (2836/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2836/1875:ℚ))
    (RatInterval.point_contains (1406/1875:ℚ)) (RatInterval.point_contains (2836/1875:ℚ))
  have h0 : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight39Corner2.range
    (RatInterval.point (2836/1875:ℚ)) (RatInterval.point (1406/1875:ℚ))
    (RatInterval.point (2836/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight39Corner3 : MinorBoxPowers := ⟨⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(34890642139709,34948438987475),(34890642139709,34948438987475)⟩,⟨(23259378556190,23336501367388),(23259378556190,23336501367388)⟩,⟨(503463869555613,503981961089963),(504856473374096,505376364344614)⟩⟩
private theorem minor300Cell5Weight39Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (401689611/10000000000 : ℝ)≤minorWeight p (2836/1875 : ℝ) (2836/1875 : ℝ) (2836/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2836/1875:ℚ))
    (RatInterval.point_contains (2836/1875:ℚ)) (RatInterval.point_contains (2836/1875:ℚ))
  have h0 : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight39Corner3.range
    (RatInterval.point (2836/1875:ℚ)) (RatInterval.point (2836/1875:ℚ))
    (RatInterval.point (2836/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight39 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (401689611/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight39Corner0Sound p hp) (minor300Cell5Weight39Corner1Sound p hp) (minor300Cell5Weight39Corner2Sound p hp) (minor300Cell5Weight39Corner3Sound p hp)

private def minor300Cell5Weight40Corner0 : MinorBoxPowers := ⟨⟨(3561920282037,3566787252126),(3561920282037,3566787252126)⟩,⟨(6449658336464,6453400888614),(6449658336464,6453400888614)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(6077064575606,6088899377189),(6077064575606,6088899377189)⟩,⟨(45131655242460,45149508921503),(45180625836796,45198511752591)⟩⟩
private theorem minor300Cell5Weight40Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (137431629/1250000000 : ℝ)≤minorWeight p (1777/2500 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1777/2500:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((137431629/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight40Corner0.range
    (RatInterval.point (1777/2500:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight40Corner1 : MinorBoxPowers := ⟨⟨(3561920282037,3566787252126),(3561920282037,3566787252126)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(8026110218752,8033007016017),(8026110218752,8033007016017)⟩,⟨(72889894827595,72927903897035),(72962871296755,73000937592711)⟩⟩
private theorem minor300Cell5Weight40Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (137431629/1250000000 : ℝ)≤minorWeight p (1777/2500 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1777/2500:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((137431629/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight40Corner1.range
    (RatInterval.point (1777/2500:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight40Corner2 : MinorBoxPowers := ⟨⟨(10831467406566,10832613313820),(10831467406566,10832613313820)⟩,⟨(6449658336464,6453400888614),(6449658336464,6453400888614)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(8856579281964,8860781081535),(8856579281964,8860781081535)⟩,⟨(69448274737635,69483607102927),(69492969497156,69528336341178)⟩⟩
private theorem minor300Cell5Weight40Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (137431629/1250000000 : ℝ)≤minorWeight p (2567/2500 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2567/2500:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((137431629/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight40Corner2.range
    (RatInterval.point (2567/2500:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight40Corner3 : MinorBoxPowers := ⟨⟨(10831467406566,10832613313820),(10831467406566,10832613313820)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(11689915071022,11697075223375),(11689915071022,11697075223375)⟩,⟨(101729071796429,101791024751831),(101796737254072,101858749193273)⟩⟩
private theorem minor300Cell5Weight40Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (137431629/1250000000 : ℝ)≤minorWeight p (2567/2500 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2567/2500:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((137431629/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight40Corner3.range
    (RatInterval.point (2567/2500:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight40 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (137431629/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight40Corner0Sound p hp) (minor300Cell5Weight40Corner1Sound p hp) (minor300Cell5Weight40Corner2Sound p hp) (minor300Cell5Weight40Corner3Sound p hp)

private def minor300Cell5Weight41Corner0 : MinorBoxPowers := ⟨⟨(6449658336464,6453400888614),(6449658336464,6453400888614)⟩,⟨(6449658336464,6453400888614),(6449658336464,6453400888614)⟩,⟨(10831467406566,10832613313820),(10831467406566,10832613313820)⟩,⟨(7430345154589,7438970889781),(7430345154589,7438970889781)⟩,⟨(42300806715437,42316821103481),(42326485512449,42342516366078)⟩⟩
private theorem minor300Cell5Weight41Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (158892439/1250000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (2567/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (2567/2500:ℚ))
  have h0 : (((158892439/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (2567/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight41Corner1 : MinorBoxPowers := ⟨⟨(6449658336464,6453400888614),(6449658336464,6453400888614)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(10831467406566,10832613313820),(10831467406566,10832613313820)⟩,⟨(9813417058868,9814139082906),(9813417058868,9814139082906)⟩,⟨(69448274737635,69483607102927),(69492969497156,69528336341178)⟩⟩
private theorem minor300Cell5Weight41Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (158892439/1250000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (2567/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (2567/2500:ℚ))
  have h0 : (((158892439/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (2567/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight41Corner2 : MinorBoxPowers := ⟨⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(6449658336464,6453400888614),(6449658336464,6453400888614)⟩,⟨(10831467406566,10832613313820),(10831467406566,10832613313820)⟩,⟨(9813417058868,9814139082906),(9813417058868,9814139082906)⟩,⟨(69448274737635,69483607102927),(69492969497156,69528336341178)⟩⟩
private theorem minor300Cell5Weight41Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (158892439/1250000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (2567/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (2567/2500:ℚ))
  have h0 : (((158892439/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (2567/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight41Corner3 : MinorBoxPowers := ⟨⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(14658431498427,14665858323385),(14658431498427,14665858323385)⟩,⟨(10831467406566,10832613313820),(10831467406566,10832613313820)⟩,⟨(12947668080125,12960791506682),(12947668080125,12960791506682)⟩,⟨(101729071796429,101791024751831),(101796737254072,101858749193273)⟩⟩
private theorem minor300Cell5Weight41Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (158892439/1250000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (2567/2500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (2567/2500:ℚ))
  have h0 : (((158892439/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (2567/2500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight41 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (158892439/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight41Corner0Sound p hp) (minor300Cell5Weight41Corner1Sound p hp) (minor300Cell5Weight41Corner2Sound p hp) (minor300Cell5Weight41Corner3Sound p hp)

private theorem minor300Cell5Weight42First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (2121/5000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (2121/5000 : ℝ)
  have h2 : (⟨(2121/5000:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2121/5000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (750349168871/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52347896063151/10000000000000:ℚ), (26231396991619/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) (right:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52347896063151/10000000000000:ℚ), (53213143152109/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26697426992207/5000000000000:ℚ), (681128232347/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(186944932451/2500000000000:ℚ), (750349168871/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) (right:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(751518628453/2500000000000:ℚ), (3019405055537/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50375448928877/10000000000000:ℚ), (12871046018487/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50375448928877/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight42Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2121/5000 : ℝ)^p+(173/100 : ℝ)^p) (2121/5000 : ℝ) := by
  let v0 : ℝ := (2121/5000 : ℝ)
  have h0 : (⟨(2121/5000:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2121/5000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(186944932451/2500000000000:ℚ), (750349168871/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) (right:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52347896063151/10000000000000:ℚ), (26231396991619/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) (right:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10619135158591/2000000000000:ℚ), (53213143152109/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(27078794654407/5000000000000:ℚ), (681128232347/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(751518628453/2500000000000:ℚ), (3019405055537/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(51138184253277/10000000000000:ℚ), (12871046018487/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (51138184253277/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight42Data : MinorBoxPowers := ⟨⟨(747779729804,750349168871),(747779729804,750349168871)⟩,⟨(747779729804,750349168871),(747779729804,750349168871)⟩,⟨(52347896063151,52462793983238),(52347896063151,52462793983238)⟩,⟨(1726890181415,1738778073323),(1726890181415,1738778073323)⟩,⟨(166023227824391,166145692904673),(166641383025728,166764466737784)⟩⟩

theorem minor300Cell5Weight42 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(104731013/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight42First p hp y hy)
  have boundY : minorWeight p (2121/5000 : ℝ) y (173/100 : ℝ)≤minorWeight p (2121/5000 : ℝ) (2121/5000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (2121/5000 : ℝ) y,minorWeight_swap p (2121/5000 : ℝ) (2121/5000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2121/5000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (2121/5000:ℚ)) (RatInterval.point_contains (2121/5000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor300Cell5Weight42Data.range (RatInterval.point (2121/5000:ℚ)) (RatInterval.point (2121/5000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((104731013/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight43First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (2121/5000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (2121/5000 : ℝ)
  have h2 : (⟨(2121/5000:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2121/5000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52347896063151/10000000000000:ℚ), (119294986442437/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) (right:=powerIntervalFromScaled (227/100:ℚ) (118904444613474,119294986442437)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52347896063151/10000000000000:ℚ), (119294986442439/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26697426992207/5000000000000:ℚ), (61079033058529/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(186944932451/2500000000000:ℚ), (750349168871/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) (right:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(751518628453/2500000000000:ℚ), (3019405055537/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50375448928877/10000000000000:ℚ), (59575995801623/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50375448928877/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight43Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2121/5000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (2121/5000 : ℝ)
  have h0 : (⟨(2121/5000:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2121/5000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(186944932451/2500000000000:ℚ), (750349168871/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) (right:=powerIntervalFromScaled (2121/5000:ℚ) (747779729804,750349168871)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(186944932451/2500000000000:ℚ), (750349168873/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1906838311/25000000000:ℚ), (384178774463/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52347896063151/10000000000000:ℚ), (26231396991619/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) (right:=powerIntervalFromScaled (173/100:ℚ) (52347896063151,52462793983238)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(210438542173867/10000000000000:ℚ), (4222205659771/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-4206950953283/200000000000:ℚ), (-209670184624941/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-209670184624941/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight43Data : MinorBoxPowers := ⟨⟨(747779729804,750349168871),(747779729804,750349168871)⟩,⟨(52347896063151,52462793983238),(52347896063151,52462793983238)⟩,⟨(0,2),(0,2)⟩,⟨(7284362831679,7293384381010),(7284362831679,7293384381010)⟩,⟨(162193144387000,162311789998627),(162792431965724,162911673650095)⟩⟩

theorem minor300Cell5Weight43 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(449672791/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight43First p hp y hy)
  have boundY : minorWeight p (2121/5000 : ℝ) y (0 : ℝ)≤minorWeight p (2121/5000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (2121/5000 : ℝ) y,minorWeight_swap p (2121/5000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(2121/5000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (2121/5000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight43Data.range (RatInterval.point (2121/5000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((449672791/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight44Corner0 : MinorBoxPowers := ⟨⟨(3447993821107,3452853589346),(3447993821107,3452853589346)⟩,⟨(3447993821107,3452853589346),(3447993821107,3452853589346)⟩,⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(4862028603775,4875743816076),(4862028603775,4875743816076)⟩,⟨(123703208672993,123784897338465),(124058896538600,124140913632515)⟩⟩
private theorem minor300Cell5Weight44Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (340835321/10000000000 : ℝ)≤minorWeight p (879/1250 : ℝ) (879/1250 : ℝ) (1949/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (879/1250:ℚ))
    (RatInterval.point_contains (879/1250:ℚ)) (RatInterval.point_contains (1949/1250:ℚ))
  have h0 : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight44Corner0.range
    (RatInterval.point (879/1250:ℚ)) (RatInterval.point (879/1250:ℚ))
    (RatInterval.point (1949/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight44Corner1 : MinorBoxPowers := ⟨⟨(3447993821107,3452853589346),(3447993821107,3452853589346)⟩,⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(10984500221215,10988545851683),(10984500221215,10988545851683)⟩,⟨(321043416154045,321335839712557),(321988212651712,322281745334792)⟩⟩
private theorem minor300Cell5Weight44Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (340835321/10000000000 : ℝ)≤minorWeight p (879/1250 : ℝ) (1949/1250 : ℝ) (1949/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (879/1250:ℚ))
    (RatInterval.point_contains (1949/1250:ℚ)) (RatInterval.point_contains (1949/1250:ℚ))
  have h0 : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight44Corner1.range
    (RatInterval.point (879/1250:ℚ)) (RatInterval.point (1949/1250:ℚ))
    (RatInterval.point (1949/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight44Corner2 : MinorBoxPowers := ⟨⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(3447993821107,3452853589346),(3447993821107,3452853589346)⟩,⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(10984500221215,10988545851683),(10984500221215,10988545851683)⟩,⟨(321043416154045,321335839712557),(321988212651712,322281745334792)⟩⟩
private theorem minor300Cell5Weight44Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (340835321/10000000000 : ℝ)≤minorWeight p (1949/1250 : ℝ) (879/1250 : ℝ) (1949/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1949/1250:ℚ))
    (RatInterval.point_contains (879/1250:ℚ)) (RatInterval.point_contains (1949/1250:ℚ))
  have h0 : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight44Corner2.range
    (RatInterval.point (1949/1250:ℚ)) (RatInterval.point (879/1250:ℚ))
    (RatInterval.point (1949/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight44Corner3 : MinorBoxPowers := ⟨⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(38244018081334,38312026299223),(38244018081334,38312026299223)⟩,⟨(24746838566891,24834929979787),(24746838566891,24834929979787)⟩,⟨(586787079600414,587414525485398),(588529528987046,589159296531908)⟩⟩
private theorem minor300Cell5Weight44Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (340835321/10000000000 : ℝ)≤minorWeight p (1949/1250 : ℝ) (1949/1250 : ℝ) (1949/1250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1949/1250:ℚ))
    (RatInterval.point_contains (1949/1250:ℚ)) (RatInterval.point_contains (1949/1250:ℚ))
  have h0 : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight44Corner3.range
    (RatInterval.point (1949/1250:ℚ)) (RatInterval.point (1949/1250:ℚ))
    (RatInterval.point (1949/1250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight44 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (340835321/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight44Corner0Sound p hp) (minor300Cell5Weight44Corner1Sound p hp) (minor300Cell5Weight44Corner2Sound p hp) (minor300Cell5Weight44Corner3Sound p hp)

private def minor300Cell5Weight45Corner0 : MinorBoxPowers := ⟨⟨(3315303794920,3320148885010),(3315303794920,3320148885010)⟩,⟨(6117342989390,6121321018399),(6117342989390,6121321018399)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(5825893079582,5838201263997),(5825893079582,5838201263997)⟩,⟨(45174278629792,45192160366511),(45227287000200,45245203645447)⟩⟩
private theorem minor300Cell5Weight45Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (518777127/5000000000 : ℝ)≤minorWeight p (2603/3750 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2603/3750:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((518777127/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight45Corner0.range
    (RatInterval.point (2603/3750:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight45Corner1 : MinorBoxPowers := ⟨⟨(3315303794920,3320148885010),(3315303794920,3320148885010)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(7939481087314,7946640303156),(7939481087314,7946640303156)⟩,⟨(76397677982291,76438459138116),(76480270391152,76521117334612)⟩⟩
private theorem minor300Cell5Weight45Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (518777127/5000000000 : ℝ)≤minorWeight p (2603/3750 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2603/3750:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((518777127/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight45Corner1.range
    (RatInterval.point (2603/3750:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight45Corner2 : MinorBoxPowers := ⟨⟨(11371174184065,11373109654532),(11371174184065,11373109654532)⟩,⟨(6117342989390,6121321018399),(6117342989390,6121321018399)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(8843965628009,8848210703803),(8843965628009,8848210703803)⟩,⟨(72376558305249,72414165371035),(72429847530939,72467496284169)⟩⟩
private theorem minor300Cell5Weight45Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (518777127/5000000000 : ℝ)≤minorWeight p (3913/3750 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3913/3750:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((518777127/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight45Corner2.range
    (RatInterval.point (3913/3750:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight45Corner3 : MinorBoxPowers := ⟨⟨(11371174184065,11373109654532),(11371174184065,11373109654532)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(12043700552642,12052486525464),(12043700552642,12052486525464)⟩,⟨(109129927015815,109198399691553),(109212545429953,109281091649011)⟩⟩
private theorem minor300Cell5Weight45Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (518777127/5000000000 : ℝ)≤minorWeight p (3913/3750 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3913/3750:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((518777127/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight45Corner3.range
    (RatInterval.point (3913/3750:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight45 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (518777127/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight45Corner0Sound p hp) (minor300Cell5Weight45Corner1Sound p hp) (minor300Cell5Weight45Corner2Sound p hp) (minor300Cell5Weight45Corner3Sound p hp)

private def minor300Cell5Weight46Corner0 : MinorBoxPowers := ⟨⟨(6117342989390,6121321018399),(6117342989390,6121321018399)⟩,⟨(6117342989390,6121321018399),(6117342989390,6121321018399)⟩,⟨(11371174184065,11373109654532),(11371174184065,11373109654532)⟩,⟨(7168857700430,7178184362790),(7168857700430,7178184362790)⟩,⟨(41929835655117,41945612629626),(41959161543949,41974957255122)⟩⟩
private theorem minor300Cell5Weight46Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1216966349/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (3913/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (3913/3750:ℚ))
  have h0 : (((1216966349/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (3913/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight46Corner1 : MinorBoxPowers := ⟨⟨(6117342989390,6121321018399),(6117342989390,6121321018399)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(11371174184065,11373109654532),(11371174184065,11373109654532)⟩,⟨(9769662668491,9770552021322),(9769662668491,9770552021322)⟩,⟨(72376558305249,72414165371035),(72429847530939,72467496284169)⟩⟩
private theorem minor300Cell5Weight46Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1216966349/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (3913/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (3913/3750:ℚ))
  have h0 : (((1216966349/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (3913/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight46Corner2 : MinorBoxPowers := ⟨⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(6117342989390,6121321018399),(6117342989390,6121321018399)⟩,⟨(11371174184065,11373109654532),(11371174184065,11373109654532)⟩,⟨(9769662668491,9770552021322),(9769662668491,9770552021322)⟩,⟨(72376558305249,72414165371035),(72429847530939,72467496284169)⟩⟩
private theorem minor300Cell5Weight46Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1216966349/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (3913/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (3913/3750:ℚ))
  have h0 : (((1216966349/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (3913/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight46Corner3 : MinorBoxPowers := ⟨⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(15251321559941,15259850160969),(15251321559941,15259850160969)⟩,⟨(11371174184065,11373109654532),(11371174184065,11373109654532)⟩,⟨(13299141116547,13314019142883),(13299141116547,13314019142883)⟩,⟨(109129927015815,109198399691553),(109212545429953,109281091649011)⟩⟩
private theorem minor300Cell5Weight46Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1216966349/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (3913/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (3913/3750:ℚ))
  have h0 : (((1216966349/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (3913/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight46 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1216966349/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight46Corner0Sound p hp) (minor300Cell5Weight46Corner1Sound p hp) (minor300Cell5Weight46Corner2Sound p hp) (minor300Cell5Weight46Corner3Sound p hp)

private theorem minor300Cell5Weight47First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (3419/7500 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (3419/7500 : ℝ)
  have h2 : (⟨(3419/7500:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3419/7500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (932588957849/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49654171803537/10000000000000:ℚ), (49759675355631/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) (right:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49654171803537/10000000000000:ℚ), (1267306607837/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50647255239607/10000000000000:ℚ), (12977219664251/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(232415789417/2500000000000:ℚ), (932588957849/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) (right:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(149489835753/400000000000:ℚ), (750547593277/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23447258636611/5000000000000:ℚ), (48171632763179/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23447258636611/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight47Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3419/7500 : ℝ)^p+(17/10 : ℝ)^p) (3419/7500 : ℝ) := by
  let v0 : ℝ := (3419/7500 : ℝ)
  have h0 : (⟨(3419/7500:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3419/7500:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(232415789417/2500000000000:ℚ), (932588957849/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) (right:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49654171803537/10000000000000:ℚ), (49759675355631/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) (right:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10116766992241/2000000000000:ℚ), (1267306607837/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51595511660429/10000000000000:ℚ), (12977219664251/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(149489835753/400000000000:ℚ), (750547593277/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(11960693423511/2500000000000:ℚ), (48171632763179/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (11960693423511/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight47Data : MinorBoxPowers := ⟨⟨(929663157668,932588957849),(929663157668,932588957849)⟩,⟨(929663157668,932588957849),(929663157668,932588957849)⟩,⟨(49654171803537,49759675355631),(49654171803537,49759675355631)⟩,⟨(2001243300266,2013859593916),(2001243300266,2013859593916)⟩,⟨(154207906172844,154318665762816),(154764621643208,154875927572173)⟩⟩

theorem minor300Cell5Weight47 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(130593797/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight47First p hp y hy)
  have boundY : minorWeight p (3419/7500 : ℝ) y (17/10 : ℝ)≤minorWeight p (3419/7500 : ℝ) (3419/7500 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (3419/7500 : ℝ) y,minorWeight_swap p (3419/7500 : ℝ) (3419/7500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3419/7500 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (3419/7500:ℚ)) (RatInterval.point_contains (3419/7500:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor300Cell5Weight47Data.range (RatInterval.point (3419/7500:ℚ)) (RatInterval.point (3419/7500:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((130593797/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell5CertifiedGain6 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((7/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 6 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 6 r j:ℝ)≤g := by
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
    have hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5581/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((147421669/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((147421669/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5581/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((147421669/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((147421669/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((166745179/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(694706643/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((166745179/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(694706643/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5581/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((147421669/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((147421669/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((166745179/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(694706643/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((166745179/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(694706643/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5581/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((147421669/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((147421669/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((71580867/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(64750271/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((185713867/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(67196857/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((185713867/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(67196857/2000000000 : ℝ) :=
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
    have hz : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((166745179/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(694706643/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((166745179/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(694706643/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5581/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((147421669/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((147421669/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(5581/7500:ℚ), (7451/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5581/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((147421669/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((147421669/1000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(614199543/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((185713867/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(67196857/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((71580867/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(64750271/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((185713867/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(67196857/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((185713867/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(67196857/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((185713867/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(67196857/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (5413/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((71580867/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(64750271/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2987/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((470410097/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(470410097/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2987/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((470410097/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(470410097/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2987/3750:ℚ), (5497/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2987/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((470410097/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((470410097/10000000000:ℚ):ℚ):ℝ)≤(470410097/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain7 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((2/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 7 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 7 r j:ℝ)≤g := by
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
    have hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1364/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1364/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1594404577/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(664273149/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1594404577/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(664273149/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1364/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1594404577/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(664273149/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1594404577/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(664273149/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1364/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((11460569/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(20733891/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((26946103/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(97499097/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((26946103/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(97499097/2500000000 : ℝ) :=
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
    have hz : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1594404577/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(664273149/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1594404577/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(664273149/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1364/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(1364/1875:ℚ), (1894/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1364/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1395898631/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1163140137/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((26946103/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(97499097/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((11460569/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(20733891/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((26946103/625000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(97499097/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((26946103/625000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(97499097/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((26946103/625000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(97499097/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (736/1875:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((11460569/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(20733891/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1406/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((401689611/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(401689611/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1406/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((401689611/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(401689611/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1406/1875:ℚ), (2836/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1406/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((401689611/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((401689611/10000000000:ℚ):ℚ):ℝ)≤(401689611/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain8 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((3/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 8 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 8 r j:ℝ)≤g := by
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
    have hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1777/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1777/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((305101999/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(158892439/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((305101999/2000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(158892439/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1777/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((305101999/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(158892439/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((305101999/2000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(158892439/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1777/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((115779233/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(104731013/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((248554699/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(449672791/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((248554699/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(449672791/10000000000 : ℝ) :=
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
    have hz : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((305101999/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(158892439/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((305101999/2000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(158892439/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1777/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(1777/2500:ℚ), (2567/2500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1777/2500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1319466961/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(137431629/1250000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((248554699/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(449672791/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((115779233/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(104731013/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((248554699/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(449672791/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((248554699/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(449672791/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((248554699/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(449672791/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (2121/5000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((115779233/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(104731013/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(879/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((340835321/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(340835321/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(879/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((340835321/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(340835321/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(879/1250:ℚ), (1949/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(879/1250 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((340835321/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((340835321/10000000000:ℚ):ℚ):ℝ)≤(340835321/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell5Weight48First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (3419/7500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (3419/7500 : ℝ)
  have h2 : (⟨(3419/7500:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3419/7500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49654171803537/10000000000000:ℚ), (124126633295219/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) (right:=powerIntervalFromScaled (23/10:ℚ) (123713776600234,124126633295219)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49654171803537/10000000000000:ℚ), (124126633295221/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50647255239607/10000000000000:ℚ), (127105672494307/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(232415789417/2500000000000:ℚ), (932588957849/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) (right:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(149489835753/400000000000:ℚ), (750547593277/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23447258636611/5000000000000:ℚ), (61684213300241/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23447258636611/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight48Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3419/7500 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (3419/7500 : ℝ)
  have h0 : (⟨(3419/7500:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3419/7500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(232415789417/2500000000000:ℚ), (932588957849/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) (right:=powerIntervalFromScaled (3419/7500:ℚ) (929663157668,932588957849)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(232415789417/2500000000000:ℚ), (932588957851/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(948256420821/10000000000000:ℚ), (23874277321/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49654171803537/10000000000000:ℚ), (49759675355631/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) (right:=powerIntervalFromScaled (17/10:ℚ) (49654171803537,49759675355631)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(99804885325109/5000000000000:ℚ), (10011646681553/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-199284677210239/10000000000000:ℚ), (-99327399778689/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-99327399778689/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight48Data : MinorBoxPowers := ⟨⟨(929663157668,932588957849),(929663157668,932588957849)⟩,⟨(49654171803537,49759675355631),(49654171803537,49759675355631)⟩,⟨(0,2),(0,2)⟩,⟨(7702463358297,7710321617173),(7702463358297,7710321617173)⟩,⟨(149591538772074,149697788560825),(150127060244096,150233831294867)⟩⟩

theorem minor300Cell5Weight48 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(257712491/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight48First p hp y hy)
  have boundY : minorWeight p (3419/7500 : ℝ) y (0 : ℝ)≤minorWeight p (3419/7500 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (3419/7500 : ℝ) y,minorWeight_swap p (3419/7500 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(3419/7500 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (3419/7500:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight48Data.range (RatInterval.point (3419/7500:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((257712491/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight49Corner0 : MinorBoxPowers := ⟨⟨(2801460512623,2806179697531),(2801460512623,2806179697531)⟩,⟨(2801460512623,2806179697531),(2801460512623,2806179697531)⟩,⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(4224174856788,4238418464756),(4224174856788,4238418464756)⟩,⟨(134255268882404,134346811932909),(134674829613393,134766769105920)⟩⟩
private theorem minor300Cell5Weight49Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (71869359/2500000000 : ℝ)≤minorWeight p (1231/1875 : ℝ) (1231/1875 : ℝ) (3011/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1231/1875:ℚ))
    (RatInterval.point_contains (1231/1875:ℚ)) (RatInterval.point_contains (3011/1875:ℚ))
  have h0 : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight49Corner0.range
    (RatInterval.point (1231/1875:ℚ)) (RatInterval.point (1231/1875:ℚ))
    (RatInterval.point (3011/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight49Corner1 : MinorBoxPowers := ⟨⟨(2801460512623,2806179697531),(2801460512623,2806179697531)⟩,⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(10554206558838,10556439295802),(10554206558838,10556439295802)⟩,⟨(365630992633259,365976519969011),(366784728301398,367131649499086)⟩⟩
private theorem minor300Cell5Weight49Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (71869359/2500000000 : ℝ)≤minorWeight p (1231/1875 : ℝ) (3011/1875 : ℝ) (3011/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1231/1875:ℚ))
    (RatInterval.point_contains (3011/1875:ℚ)) (RatInterval.point_contains (3011/1875:ℚ))
  have h0 : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight49Corner1.range
    (RatInterval.point (1231/1875:ℚ)) (RatInterval.point (3011/1875:ℚ))
    (RatInterval.point (3011/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight49Corner2 : MinorBoxPowers := ⟨⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(2801460512623,2806179697531),(2801460512623,2806179697531)⟩,⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(10554206558838,10556439295802),(10554206558838,10556439295802)⟩,⟨(365630992633259,365976519969011),(366784728301398,367131649499086)⟩⟩
private theorem minor300Cell5Weight49Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (71869359/2500000000 : ℝ)≤minorWeight p (3011/1875 : ℝ) (1231/1875 : ℝ) (3011/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3011/1875:ℚ))
    (RatInterval.point_contains (1231/1875:ℚ)) (RatInterval.point_contains (3011/1875:ℚ))
  have h0 : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight49Corner2.range
    (RatInterval.point (3011/1875:ℚ)) (RatInterval.point (1231/1875:ℚ))
    (RatInterval.point (3011/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight49Corner3 : MinorBoxPowers := ⟨⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(41806387339720,41885671077708),(41806387339720,41885671077708)⟩,⟨(26281330409665,26381107407713),(26281330409665,26381107407713)⟩,⟨(680818166388062,681572745704221),(682974279348647,683731815771969)⟩⟩
private theorem minor300Cell5Weight49Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (71869359/2500000000 : ℝ)≤minorWeight p (3011/1875 : ℝ) (3011/1875 : ℝ) (3011/1875 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3011/1875:ℚ))
    (RatInterval.point_contains (3011/1875:ℚ)) (RatInterval.point_contains (3011/1875:ℚ))
  have h0 : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight49Corner3.range
    (RatInterval.point (3011/1875:ℚ)) (RatInterval.point (3011/1875:ℚ))
    (RatInterval.point (3011/1875:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight49 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (71869359/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight49Corner0Sound p hp) (minor300Cell5Weight49Corner1Sound p hp) (minor300Cell5Weight49Corner2Sound p hp) (minor300Cell5Weight49Corner3Sound p hp)

private def minor300Cell5Weight50Corner0 : MinorBoxPowers := ⟨⟨(3080385744707,3085187429582),(3080385744707,3085187429582)⟩,⟨(5796687683115,5800870308689),(5796687683115,5800870308689)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(5580025617666,5592756292861),(5580025617666,5592756292861)⟩,⟨(45336713896514,45354702656152),(45393850742143,45411877183616)⟩⟩
private theorem minor300Cell5Weight50Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (122202137/1250000000 : ℝ)≤minorWeight p (5081/7500 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (5081/7500:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((122202137/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight50Corner0.range
    (RatInterval.point (5081/7500:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight50Corner1 : MinorBoxPowers := ⟨⟨(3080385744707,3085187429582),(3080385744707,3085187429582)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(7847783065725,7855216043399),(7847783065725,7855216043399)⟩,⟨(80137785522773,80181568932858),(80230750888038,80274609516211)⟩⟩
private theorem minor300Cell5Weight50Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (122202137/1250000000 : ℝ)≤minorWeight p (5081/7500 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (5081/7500:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((122202137/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight50Corner1.range
    (RatInterval.point (5081/7500:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight50Corner2 : MinorBoxPowers := ⟨⟨(11928578144970,11931364732723),(11928578144970,11931364732723)⟩,⟨(5796687683115,5800870308689),(5796687683115,5800870308689)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(8826247321809,8830553069086),(8826247321809,8830553069086)⟩,⟨(75522612115127,75562697697106),(75585146631421,75625281832948)⟩⟩
private theorem minor300Cell5Weight50Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (122202137/1250000000 : ℝ)≤minorWeight p (7951/7500 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (7951/7500:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((122202137/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight50Corner2.range
    (RatInterval.point (7951/7500:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight50Corner3 : MinorBoxPowers := ⟨⟨(11928578144970,11931364732723),(11928578144970,11931364732723)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(12402811513331,12413289653492),(12402811513331,12413289653492)⟩,⟨(116958265989195,117033778387547),(117057422060920,117133024529360)⟩⟩
private theorem minor300Cell5Weight50Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (122202137/1250000000 : ℝ)≤minorWeight p (7951/7500 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (7951/7500:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((122202137/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight50Corner3.range
    (RatInterval.point (7951/7500:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight50 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (122202137/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight50Corner0Sound p hp) (minor300Cell5Weight50Corner1Sound p hp) (minor300Cell5Weight50Corner2Sound p hp) (minor300Cell5Weight50Corner3Sound p hp)

private def minor300Cell5Weight51Corner0 : MinorBoxPowers := ⟨⟨(5796687683115,5800870308689),(5796687683115,5800870308689)⟩,⟨(5796687683115,5800870308689),(5796687683115,5800870308689)⟩,⟨(11928578144970,11931364732723),(11928578144970,11931364732723)⟩,⟨(6912161899123,6922140499705),(6912161899123,6922140499705)⟩,⟨(41681404227002,41697022692145),(41714388573694,41730028061856)⟩⟩
private theorem minor300Cell5Weight51Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (116580397/1000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (7951/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (7951/7500:ℚ))
  have h0 : (((116580397/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (7951/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight51Corner1 : MinorBoxPowers := ⟨⟨(5796687683115,5800870308689),(5796687683115,5800870308689)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(11928578144970,11931364732723),(11928578144970,11931364732723)⟩,⟨(9721307896462,9722381284047),(9721307896462,9722381284047)⟩,⟨(75522612115127,75562697697106),(75585146631421,75625281832948)⟩⟩
private theorem minor300Cell5Weight51Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (116580397/1000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (7951/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (7951/7500:ℚ))
  have h0 : (((116580397/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (7951/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight51Corner2 : MinorBoxPowers := ⟨⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(5796687683115,5800870308689),(5796687683115,5800870308689)⟩,⟨(11928578144970,11931364732723),(11928578144970,11931364732723)⟩,⟨(9721307896462,9722381284047),(9721307896462,9722381284047)⟩,⟨(75522612115127,75562697697106),(75585146631421,75625281832948)⟩⟩
private theorem minor300Cell5Weight51Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (116580397/1000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (7951/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (7951/7500:ℚ))
  have h0 : (((116580397/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (7951/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight51Corner3 : MinorBoxPowers := ⟨⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(15860040595000,15869732205488),(15860040595000,15869732205488)⟩,⟨(11928578144970,11931364732723),(11928578144970,11931364732723)⟩,⟨(13655414511795,13672108465780),(13655414511795,13672108465780)⟩,⟨(116958265989195,117033778387547),(117057422060920,117133024529360)⟩⟩
private theorem minor300Cell5Weight51Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (116580397/1000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (7951/7500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (7951/7500:ℚ))
  have h0 : (((116580397/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (7951/7500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight51 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (116580397/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight51Corner0Sound p hp) (minor300Cell5Weight51Corner1Sound p hp) (minor300Cell5Weight51Corner2Sound p hp) (minor300Cell5Weight51Corner3Sound p hp)

private theorem minor300Cell5Weight52First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (7313/15000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (7313/15000 : ℝ)
  have h2 : (⟨(7313/15000:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7313/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (571140600377/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11763694881053/2500000000000:ℚ), (47151401801413/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) (right:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11763694881053/2500000000000:ℚ), (48293683002167/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5999484389337/1250000000000:ℚ), (2472636569711/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(569501734319/5000000000000:ℚ), (571140600377/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) (right:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1144698485981/2500000000000:ℚ), (919307910367/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43399335562861/10000000000000:ℚ), (5609242181287/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43399335562861/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight52Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((7313/15000 : ℝ)^p+(167/100 : ℝ)^p) (7313/15000 : ℝ) := by
  let v0 : ℝ := (7313/15000 : ℝ)
  have h0 : (⟨(7313/15000:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7313/15000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(569501734319/5000000000000:ℚ), (571140600377/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) (right:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11763694881053/2500000000000:ℚ), (47151401801413/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) (right:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(963875659857/200000000000:ℚ), (48293683002167/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(49157658652707/10000000000000:ℚ), (2472636569711/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1144698485981/2500000000000:ℚ), (919307910367/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5570139887609/1250000000000:ℚ), (5609242181287/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5570139887609/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight52Data : MinorBoxPowers := ⟨⟨(1139003468638,1142281200754),(1139003468638,1142281200754)⟩,⟨(1139003468638,1142281200754),(1139003468638,1142281200754)⟩,⟨(47054779524212,47151401801413),(47054779524212,47151401801413)⟩,⟨(2296322260240,2309557617863),(2296322260240,2309557617863)⟩,⟨(143468374603513,143568700527240),(143969485375845,144070293559517)⟩⟩

theorem minor300Cell5Weight52 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(8049013/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight52First p hp y hy)
  have boundY : minorWeight p (7313/15000 : ℝ) y (167/100 : ℝ)≤minorWeight p (7313/15000 : ℝ) (7313/15000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (7313/15000 : ℝ) y,minorWeight_swap p (7313/15000 : ℝ) (7313/15000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(7313/15000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (7313/15000:ℚ)) (RatInterval.point_contains (7313/15000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor300Cell5Weight52Data.range (RatInterval.point (7313/15000:ℚ)) (RatInterval.point (7313/15000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((8049013/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight53First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (7313/15000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (7313/15000 : ℝ)
  have h2 : (⟨(7313/15000:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7313/15000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11763694881053/2500000000000:ℚ), (129087534227713/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) (right:=powerIntervalFromScaled (233/100:ℚ) (128651508089252,129087534227713)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11763694881053/2500000000000:ℚ), (25817506845543/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5999484389337/1250000000000:ℚ), (132185635049181/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(569501734319/5000000000000:ℚ), (571140600377/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) (right:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1144698485981/2500000000000:ℚ), (919307910367/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43399335562861/10000000000000:ℚ), (127606841105257/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43399335562861/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight53Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((7313/15000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (7313/15000 : ℝ)
  have h0 : (⟨(7313/15000:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7313/15000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(569501734319/5000000000000:ℚ), (571140600377/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) (right:=powerIntervalFromScaled (7313/15000:ℚ) (1139003468638,1142281200754)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(569501734319/5000000000000:ℚ), (285570300189/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(116178353801/1000000000000:ℚ), (46787837983/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11763694881053/2500000000000:ℚ), (47151401801413/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) (right:=powerIntervalFromScaled (167/100:ℚ) (47054779524212,47151401801413)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(47290053421833/2500000000000:ℚ), (94868620424443/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-47143864327719/2500000000000:ℚ), (-187990517737757/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-187990517737757/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight53Data : MinorBoxPowers := ⟨⟨(1139003468638,1142281200754),(1139003468638,1142281200754)⟩,⟨(47054779524212,47151401801413),(47054779524212,47151401801413)⟩,⟨(0,2),(0,2)⟩,⟨(8101735944789,8108400676872),(8101735944789,8108400676872)⟩,⟨(137983154521860,138078231987000),(138460821341494,138556353610855)⟩⟩

theorem minor300Cell5Weight53 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(587636999/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight53First p hp y hy)
  have boundY : minorWeight p (7313/15000 : ℝ) y (0 : ℝ)≤minorWeight p (7313/15000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (7313/15000 : ℝ) y,minorWeight_swap p (7313/15000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(7313/15000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (7313/15000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight53Data.range (RatInterval.point (7313/15000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((587636999/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight54Corner0 : MinorBoxPowers := ⟨⟨(2241559793609,2245998120895),(2241559793609,2245998120895)⟩,⟨(2241559793609,2245998120895),(2241559793609,2245998120895)⟩,⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(3632127361851,3646524951886),(3632127361851,3646524951886)⟩,⟨(147050731348015,147154514878312),(147543956949250,147648218337625)⟩⟩
private theorem minor300Cell5Weight54Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (60262707/2500000000 : ℝ)≤minorWeight p (2287/3750 : ℝ) (2287/3750 : ℝ) (6197/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2287/3750:ℚ))
    (RatInterval.point_contains (2287/3750:ℚ)) (RatInterval.point_contains (6197/3750:ℚ))
  have h0 : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight54Corner0.range
    (RatInterval.point (2287/3750:ℚ)) (RatInterval.point (2287/3750:ℚ))
    (RatInterval.point (6197/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight54Corner1 : MinorBoxPowers := ⟨⟨(2241559793609,2245998120895),(2241559793609,2245998120895)⟩,⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(10079821184279,10080135459421),(10079821184279,10080135459421)⟩,⟨(416354313948657,416761985124574),(417752240425367,418161648235728)⟩⟩
private theorem minor300Cell5Weight54Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (60262707/2500000000 : ℝ)≤minorWeight p (2287/3750 : ℝ) (6197/3750 : ℝ) (6197/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2287/3750:ℚ))
    (RatInterval.point_contains (6197/3750:ℚ)) (RatInterval.point_contains (6197/3750:ℚ))
  have h0 : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight54Corner1.range
    (RatInterval.point (2287/3750:ℚ)) (RatInterval.point (6197/3750:ℚ))
    (RatInterval.point (6197/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight54Corner2 : MinorBoxPowers := ⟨⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(2241559793609,2245998120895),(2241559793609,2245998120895)⟩,⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(10079821184279,10080135459421),(10079821184279,10080135459421)⟩,⟨(416354313948657,416761985124574),(417752240425367,418161648235728)⟩⟩
private theorem minor300Cell5Weight54Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (60262707/2500000000 : ℝ)≤minorWeight p (6197/3750 : ℝ) (2287/3750 : ℝ) (6197/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (6197/3750:ℚ))
    (RatInterval.point_contains (2287/3750:ℚ)) (RatInterval.point_contains (6197/3750:ℚ))
  have h0 : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight54Corner2.range
    (RatInterval.point (6197/3750:ℚ)) (RatInterval.point (2287/3750:ℚ))
    (RatInterval.point (6197/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight54Corner3 : MinorBoxPowers := ⟨⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(45584132034765,45675813472549),(45584132034765,45675813472549)⟩,⟨(27862909605088,27975101299429),(27862909605088,27975101299429)⟩,⟨(786561147126433,787462763297027),(789203043446095,790108383286049)⟩⟩
private theorem minor300Cell5Weight54Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (60262707/2500000000 : ℝ)≤minorWeight p (6197/3750 : ℝ) (6197/3750 : ℝ) (6197/3750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (6197/3750:ℚ))
    (RatInterval.point_contains (6197/3750:ℚ)) (RatInterval.point_contains (6197/3750:ℚ))
  have h0 : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight54Corner3.range
    (RatInterval.point (6197/3750:ℚ)) (RatInterval.point (6197/3750:ℚ))
    (RatInterval.point (6197/3750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight54 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (60262707/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight54Corner0Sound p hp) (minor300Cell5Weight54Corner1Sound p hp) (minor300Cell5Weight54Corner2Sound p hp) (minor300Cell5Weight54Corner3Sound p hp)

private def minor300Cell5Weight55Corner0 : MinorBoxPowers := ⟨⟨(2856878585954,2861616976693),(2856878585954,2861616976693)⟩,⟨(5487481758985,5491839471969),(5487481758985,5491839471969)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(5339457081128,5352560248633),(5339457081128,5352560248633)⟩,⟨(45618595850469,45636770694713),(45679978536953,45698193963777)⟩⟩
private theorem minor300Cell5Weight55Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (919775217/10000000000 : ℝ)≤minorWeight p (413/625 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (413/625:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((919775217/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight55Corner0.range
    (RatInterval.point (413/625:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight55Corner1 : MinorBoxPowers := ⟨⟨(2856878585954,2861616976693),(2856878585954,2861616976693)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(7751020591005,7758737924173),(7751020591005,7758737924173)⟩,⟨(84119545168831,84166575168899),(84223698023512,84270813621107)⟩⟩
private theorem minor300Cell5Weight55Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (919775217/10000000000 : ℝ)≤minorWeight p (413/625 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (413/625:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((919775217/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight55Corner1.range
    (RatInterval.point (413/625:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight55Corner2 : MinorBoxPowers := ⟨⟨(12503967654668,12507669060727),(12503967654668,12507669060727)⟩,⟨(5487481758985,5491839471969),(5487481758985,5491839471969)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(8803425085020,8807808776714),(8803425085020,8807808776714)⟩,⟨(78895685128631,78938466288519),(78968171386154,79011010894818)⟩⟩
private theorem minor300Cell5Weight55Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (919775217/10000000000 : ℝ)≤minorWeight p (673/625 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (673/625:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((919775217/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight55Corner2.range
    (RatInterval.point (673/625:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight55Corner3 : MinorBoxPowers := ⟨⟨(12503967654668,12507669060727),(12503967654668,12507669060727)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(12767250962228,12779488264181),(12767250962228,12779488264181)⟩,⟨(125232493892590,125315596537036),(125349881710615,125433093095483)⟩⟩
private theorem minor300Cell5Weight55Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (919775217/10000000000 : ℝ)≤minorWeight p (673/625 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (673/625:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((919775217/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight55Corner3.range
    (RatInterval.point (673/625:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight55 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (919775217/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight55Corner0Sound p hp) (minor300Cell5Weight55Corner1Sound p hp) (minor300Cell5Weight55Corner2Sound p hp) (minor300Cell5Weight55Corner3Sound p hp)

private def minor300Cell5Weight56Corner0 : MinorBoxPowers := ⟨⟨(5487481758985,5491839471969),(5487481758985,5491839471969)⟩,⟨(5487481758985,5491839471969),(5487481758985,5491839471969)⟩,⟨(12503967654668,12507669060727),(12503967654668,12507669060727)⟩,⟨(6660253657158,6670835923905),(6660253657158,6670835923905)⟩,⟨(41554252936982,41569790424725),(41590934544263,41606495382532)⟩⟩
private theorem minor300Cell5Weight56Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1117447589/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (673/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (673/625:ℚ))
  have h0 : (((1117447589/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (673/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight56Corner1 : MinorBoxPowers := ⟨⟨(5487481758985,5491839471969),(5487481758985,5491839471969)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(12503967654668,12507669060727),(12503967654668,12507669060727)⟩,⟨(9668354376404,9669628227343),(9668354376404,9669628227343)⟩,⟨(78895685128631,78938466288519),(78968171386154,79011010894818)⟩⟩
private theorem minor300Cell5Weight56Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1117447589/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (673/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (673/625:ℚ))
  have h0 : (((1117447589/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (673/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight56Corner2 : MinorBoxPowers := ⟨⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(5487481758985,5491839471969),(5487481758985,5491839471969)⟩,⟨(12503967654668,12507669060727),(12503967654668,12507669060727)⟩,⟨(9668354376404,9669628227343),(9668354376404,9669628227343)⟩,⟨(78895685128631,78938466288519),(78968171386154,79011010894818)⟩⟩
private theorem minor300Cell5Weight56Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1117447589/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (673/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (673/625:ℚ))
  have h0 : (((1117447589/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (673/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight56Corner3 : MinorBoxPowers := ⟨⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(16484799225009,16495716727771),(16484799225009,16495716727771)⟩,⟨(12503967654668,12507669060727),(12503967654668,12507669060727)⟩,⟨(14016490754922,14035062500554),(14016490754922,14035062500554)⟩,⟨(125232493892590,125315596537036),(125349881710615,125433093095483)⟩⟩
private theorem minor300Cell5Weight56Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (1117447589/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (673/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (673/625:ℚ))
  have h0 : (((1117447589/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (673/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight56 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1117447589/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight56Corner0Sound p hp) (minor300Cell5Weight56Corner1Sound p hp) (minor300Cell5Weight56Corner2Sound p hp) (minor300Cell5Weight56Corner3Sound p hp)

private theorem minor300Cell5Weight57First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (649/1250 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (649/1250 : ℝ)
  have h2 : (⟨(649/1250:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (649/1250:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1381372306349/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(44548021552693/10000000000000:ℚ), (22318129890759/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) (right:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(44548021552693/10000000000000:ℚ), (46017632087867/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22719490991873/5000000000000:ℚ), (5890256907247/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1377755279147/10000000000000:ℚ), (1381372306349/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) (right:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(553857622217/1000000000000:ℚ), (5558642160749/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(39880339822997/10000000000000:ℚ), (20791739517903/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (39880339822997/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight57Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((649/1250 : ℝ)^p+(41/25 : ℝ)^p) (649/1250 : ℝ) := by
  let v0 : ℝ := (649/1250 : ℝ)
  have h0 : (⟨(649/1250:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (649/1250:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1377755279147/10000000000000:ℚ), (1381372306349/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) (right:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(44548021552693/10000000000000:ℚ), (22318129890759/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) (right:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(287036105199/62500000000:ℚ), (46017632087867/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11711073092119/2500000000000:ℚ), (5890256907247/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(553857622217/1000000000000:ℚ), (5558642160749/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(41285650207727/10000000000000:ℚ), (20791739517903/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (41285650207727/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell5Weight57Data : MinorBoxPowers := ⟨⟨(1377755279147,1381372306349),(1377755279147,1381372306349)⟩,⟨(1377755279147,1381372306349),(1377755279147,1381372306349)⟩,⟨(44548021552693,44636259781518),(44548021552693,44636259781518)⟩,⟨(2612194029028,2625927642580),(2612194029028,2625927642580)⟩,⟨(133755746174292,133846817676132),(134206576125938,134298073189050)⟩⟩

theorem minor300Cell5Weight57 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(39264521/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight57First p hp y hy)
  have boundY : minorWeight p (649/1250 : ℝ) y (41/25 : ℝ)≤minorWeight p (649/1250 : ℝ) (649/1250 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (649/1250 : ℝ) y,minorWeight_swap p (649/1250 : ℝ) (649/1250 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(649/1250 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell5Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (649/1250:ℚ)) (RatInterval.point_contains (649/1250:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor300Cell5Weight57Data.range (RatInterval.point (649/1250:ℚ)) (RatInterval.point (649/1250:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((39264521/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell5Weight58First (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (649/1250 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (649/1250 : ℝ)
  have h2 : (⟨(649/1250:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (649/1250:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(44548021552693/10000000000000:ℚ), (33544853973189/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) (right:=powerIntervalFromScaled (59/25:ℚ) (133719347573079,134179415892756)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(44548021552693/10000000000000:ℚ), (67089707946379/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22719490991873/5000000000000:ℚ), (27479944374837/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1377755279147/10000000000000:ℚ), (1381372306349/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) (right:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(553857622217/1000000000000:ℚ), (5558642160749/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(39880339822997/10000000000000:ℚ), (26372229130403/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (39880339822997/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell5Weight58Second (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((649/1250 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (649/1250 : ℝ)
  have h0 : (⟨(649/1250:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (649/1250:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(51/50:ℚ), (128/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(201/50:ℚ), (503/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1377755279147/10000000000000:ℚ), (1381372306349/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) (right:=powerIntervalFromScaled (649/1250:ℚ) (1377755279147,1381372306349)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1377755279147/10000000000000:ℚ), (1381372306351/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1405310384729/10000000000000:ℚ), (176815655213/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(44548021552693/10000000000000:ℚ), (22318129890759/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) (right:=powerIntervalFromScaled (41/25:ℚ) (44548021552693,44636259781518)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(7163321865673/400000000000:ℚ), (179616309360829/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-1782109989761/100000000000:ℚ), (-177668521400121/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-177668521400121/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell5Weight58Data : MinorBoxPowers := ⟨⟨(1377755279147,1381372306349),(1377755279147,1381372306349)⟩,⟨(44548021552693,44636259781518),(44548021552693,44636259781518)⟩,⟨(0,2),(0,2)⟩,⟨(8482088834683,8487545246288),(8482088834683,8487545246288)⟩,⟨(127317766676680,127402805260817),(127743022672149,127828457164566)⟩⟩

theorem minor300Cell5Weight58 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(666642643/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell5Weight58First p hp y hy)
  have boundY : minorWeight p (649/1250 : ℝ) y (0 : ℝ)≤minorWeight p (649/1250 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (649/1250 : ℝ) y,minorWeight_swap p (649/1250 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(649/1250 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell5Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell5Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (649/1250:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell5Weight58Data.range (RatInterval.point (649/1250:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((666642643/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell5Weight59Corner0 : MinorBoxPowers := ⟨⟨(1761991633489,1766042665160),(1761991633489,1766042665160)⟩,⟨(1761991633489,1766042665160),(1761991633489,1766042665160)⟩,⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(3085724148671,3099929365015),(3085724148671,3099929365015)⟩,⟨(162254046577944,162372752738537),(162832462676914,162951744197929)⟩⟩
private theorem minor300Cell5Weight59Corner0Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (18936429/1000000000 : ℝ)≤minorWeight p (352/625 : ℝ) (352/625 : ℝ) (1062/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (352/625:ℚ))
    (RatInterval.point_contains (352/625:ℚ)) (RatInterval.point_contains (1062/625:ℚ))
  have h0 : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight59Corner0.range
    (RatInterval.point (352/625:ℚ)) (RatInterval.point (352/625:ℚ))
    (RatInterval.point (1062/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight59Corner1 : MinorBoxPowers := ⟨⟨(1761991633489,1766042665160),(1761991633489,1766042665160)⟩,⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(9559802432481,9561483687703),(9559802432481,9561483687703)⟩,⟨(473781657732840,474261641123538),(475463808551537,475945938824823)⟩⟩
private theorem minor300Cell5Weight59Corner1Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (18936429/1000000000 : ℝ)≤minorWeight p (352/625 : ℝ) (1062/625 : ℝ) (1062/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (352/625:ℚ))
    (RatInterval.point_contains (1062/625:ℚ)) (RatInterval.point_contains (1062/625:ℚ))
  have h0 : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight59Corner1.range
    (RatInterval.point (352/625:ℚ)) (RatInterval.point (1062/625:ℚ))
    (RatInterval.point (1062/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight59Corner2 : MinorBoxPowers := ⟨⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(1761991633489,1766042665160),(1761991633489,1766042665160)⟩,⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(9559802432481,9561483687703),(9559802432481,9561483687703)⟩,⟨(473781657732840,474261641123538),(475463808551537,475945938824823)⟩⟩
private theorem minor300Cell5Weight59Corner2Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (18936429/1000000000 : ℝ)≤minorWeight p (1062/625 : ℝ) (352/625 : ℝ) (1062/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1062/625:ℚ))
    (RatInterval.point_contains (352/625:ℚ)) (RatInterval.point_contains (1062/625:ℚ))
  have h0 : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight59Corner2.range
    (RatInterval.point (1062/625:ℚ)) (RatInterval.point (352/625:ℚ))
    (RatInterval.point (1062/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell5Weight59Corner3 : MinorBoxPowers := ⟨⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(49583637997779,49688898127814),(49583637997779,49688898127814)⟩,⟨(29491630145512,29616977456465),(29491630145512,29616977456465)⟩,⟨(905081350040630,906152201570217),(908290166509501,909365659212011)⟩⟩
private theorem minor300Cell5Weight59Corner3Sound (p : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) :
    (18936429/1000000000 : ℝ)≤minorWeight p (1062/625 : ℝ) (1062/625 : ℝ) (1062/625 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell5Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1062/625:ℚ))
    (RatInterval.point_contains (1062/625:ℚ)) (RatInterval.point_contains (1062/625:ℚ))
  have h0 : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell5Weight59Corner3.range
    (RatInterval.point (1062/625:ℚ)) (RatInterval.point (1062/625:ℚ))
    (RatInterval.point (1062/625:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell5Weight59 (p x y z : ℝ) (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (18936429/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell5Weight59Corner0Sound p hp) (minor300Cell5Weight59Corner1Sound p hp) (minor300Cell5Weight59Corner2Sound p hp) (minor300Cell5Weight59Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell5CertifiedGain9 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 9 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 9 r j:ℝ)≤g := by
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
    have hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2603/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((311295371/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((311295371/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2603/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((311295371/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((311295371/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1460496123/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1216966349/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1460496123/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1216966349/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2603/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((311295371/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((311295371/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1460496123/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1216966349/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1460496123/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1216966349/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2603/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((311295371/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((311295371/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((72185159/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(130593797/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((569797879/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(257712491/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((569797879/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(257712491/5000000000 : ℝ) :=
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
    have hz : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1460496123/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1216966349/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1460496123/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1216966349/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2603/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((311295371/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((311295371/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(2603/3750:ℚ), (3913/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2603/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((311295371/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((311295371/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(518777127/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((569797879/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(257712491/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((72185159/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(130593797/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((569797879/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(257712491/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((569797879/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(257712491/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((569797879/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(257712491/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (3419/7500:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((72185159/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(130593797/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1231/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((71869359/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(71869359/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1231/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((71869359/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(71869359/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(1231/1875:ℚ), (3011/1875:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(1231/1875 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((71869359/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((71869359/2500000000:ℚ):ℚ):ℝ)≤(71869359/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain10 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((11/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 10 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 10 r j:ℝ)≤g := by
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
    have hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5081/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293312543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((293312543/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5081/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293312543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((293312543/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1399095529/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(116580397/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1399095529/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(116580397/1000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5081/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293312543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((293312543/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1399095529/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(116580397/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1399095529/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(116580397/1000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5081/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293312543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((293312543/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((177962291/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8049013/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((324813821/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(587636999/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((324813821/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(587636999/10000000000 : ℝ) :=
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
    have hz : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1399095529/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(116580397/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1399095529/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(116580397/1000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5081/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293312543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((293312543/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(5081/7500:ℚ), (7951/7500:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(5081/7500 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((293312543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((293312543/2500000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(122202137/1250000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((324813821/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(587636999/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((177962291/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8049013/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((324813821/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(587636999/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((324813821/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(587636999/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((324813821/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(587636999/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (7313/15000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((177962291/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(8049013/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2287/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((60262707/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(60262707/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2287/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((60262707/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(60262707/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(2287/3750:ℚ), (6197/3750:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(2287/3750 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((60262707/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((60262707/2500000000:ℚ):ℚ):ℝ)≤(60262707/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell5CertifiedGain11 {p t s : ℝ} {X : Triple}
    (hp : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (11000560839/10000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(690932117/625000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell5CertifiedGain 11 r j:ℝ) else (moving300BernsteinCell5CertifiedGain 11 r j:ℝ)≤g := by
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
    have hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(413/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(413/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((83816403/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1117447589/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((83816403/625000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1117447589/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(413/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((83816403/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1117447589/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((83816403/625000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1117447589/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(413/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((217032949/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(39264521/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((736967701/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(666642643/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((736967701/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(666642643/10000000000 : ℝ) :=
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
    have hz : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((83816403/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (6000560839/5000000000 : ℝ)*(1117447589/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((83816403/625000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(1117447589/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(413/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(413/625:ℚ), (673/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(413/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1103833429/10000000000:ℚ):ℚ):ℝ)≤(6000560839/5000000000 : ℝ)*(919775217/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((736967701/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(666642643/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((217032949/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(39264521/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((736967701/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(666642643/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((736967701/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(666642643/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((736967701/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(666642643/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (649/1250:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell5Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((217032949/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(690932117/625000000 : ℝ)*(39264521/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(352/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((18936429/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(18936429/1000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(352/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((18936429/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(18936429/1000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(352/625:ℚ), (1062/625:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(352/625 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell5Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((18936429/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((18936429/1000000000:ℚ):ℚ):ℝ)≤(18936429/1000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300Cell5Closed {p : ℝ} (hpI : (⟨(151/50:ℚ), (378/125:ℚ)⟩ : RatInterval).Contains p)
    (X : Triple) (hBox : ClosedCyclicBox (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) X)
    (hMean : averageOffDiagonal X=1) : 0≤tripleDeficit p (cyclicConstant p) X := by
  obtain ⟨t, ht, hMax, hLo, hHi⟩ := contact300Cell5 p hpI
  have hp₂ : 2<p := (show (2:ℝ)<(151/50 : ℝ) by norm_num).trans_le (by simpa using hpI.1)
  have hT : (⟨(538/625:ℚ), (548/625:ℚ)⟩ : RatInterval).Contains t := by
    constructor
    · simpa using ht.1.le
    · simpa using ht.2.le
  have hTL : (1/2:ℝ)≤t := (show (1/2:ℝ)≤(538/625 : ℝ) by norm_num).trans ht.1.le
  have hTU : t<2 := ht.2.trans (by norm_num)
  have tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X :=
    movingTube_of_uniform_box hT hBox (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tubeCast : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have controls := moving300BernsteinCell5CertifiedControls (X-cyclicContact t) (cyclicContact_off_mean hMean t)
  refine movingBernsteinDeficit_nonneg (by decide : 0<12) hp₂
    (by norm_num : (538/625 : ℝ)<(548/625 : ℝ)) ⟨ht.1.le,ht.2.le⟩ ⟨hTL,hTU.le⟩ hTU hMax X
    (fun i r j ↦ (moving300BernsteinCell5CertifiedGain i r j:ℝ)) (cyclicContact_off_mean hMean t) ?_ ?_
    (by simpa [Rat.cast_div] using controls.1)
    (by simpa [Rat.cast_div] using controls.2.1)
    (by simpa [Rat.cast_div] using controls.2.2)
  · intro s hs r
    exact movingTube_nonzero_along_path hT tubeCast hs
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) r
  intro i s hs r j
  fin_cases i
  · exact moving300BernsteinCell5CertifiedGain0 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(0:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain1 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(1:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain2 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(2:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain3 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(3:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain4 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(4:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain5 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(5:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain6 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(6:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain7 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(7:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain8 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(8:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain9 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(9:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain10 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(10:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell5CertifiedGain11 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(11:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

theorem solution {p : ℝ} (ha : (151/50:ℝ)≤p) (hb : p≤(378/125:ℝ)) (X : Triple)
    (box : ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X)
    (mean : averageOffDiagonal X = 1) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact moving300Cell5Closed ⟨by simpa using ha,by simpa using hb⟩ X box mean

#print axioms solution
