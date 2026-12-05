-- Prove2me | solution 1 for Hlawka290.bridge_moving_contact_14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:10:35.446898+00:00
-- url     : https://prove2.me/submissions/f5c3cfc6-76a8-4c2e-a218-7bf099ac34f8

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

theorem contact300Cell14LoSlope (p : ℝ) (hpI : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0<contactRatioSlopeNumerator p (17017/20000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(17017/20000 : ℝ) := by norm_num
  let v0 : ℝ := (17017/20000 : ℝ)
  have h0 : (⟨(17017/20000:ℚ), (17017/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17017/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(50/153:ℚ), (125/382:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(2983/20000:ℚ), (2983/20000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(305014295249/500000000000:ℚ), (3052114218613/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17017/20000:ℚ) (6100285904980,6104228437226)) (right:=powerIntervalFromScaled (17017/20000:ℚ) (6100285904980,6104228437226)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(1305014295249/500000000000:ℚ), (13052114218613/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(3420570862107/2500000000000:ℚ), (13688575829333/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1305014295249/500000000000:ℚ) (13682283448428,13687899292612)) (right:=powerIntervalFromScaled (13052114218613/5000000000000:ℚ) (13682958823561,13688575829333)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(29599690399/10000000000000:ℚ), (7456459859/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2983/20000:ℚ) (29599690399,29825839436)) (right:=powerIntervalFromScaled (2983/20000:ℚ) (29599690399,29825839436)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(29599690399/5000000000000:ℚ), (7456459859/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(83166354814021/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(83225554194819/10000000000000:ℚ), (83456912546163/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(9993266898227/5000000000000:ℚ), (5005709416423/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83225554194819/10000000000000:ℚ) (19986533796454,20004657385446)) (right:=powerIntervalFromScaled (83456912546163/10000000000000:ℚ) (20004673851626,20022837665692)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (14326036886041/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4773102095799/10000000000000:ℚ), (4775345628681/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(3420570862107/1250000000000:ℚ), (13688575829333/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(1835432307791/2500000000000:ℚ), (1847654465553/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(22983/20000:ℚ), (22983/20000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5485010273387/10000000000000:ℚ), (5487588429199/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(8194695019229/10000000000000:ℚ), (4101782777973/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(257/125:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(3584818654863/5000000000000:ℚ), (1793567737329/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17017/20000:ℚ) (7169637309726,7174270949316)) (right:=powerIntervalFromScaled (17017/20000:ℚ) (7169637309726,7174270949316)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(2381508084329/1250000000000:ℚ), (19094048801779/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3420570862107/2500000000000:ℚ) (19052064674632,19075972225946)) (right:=powerIntervalFromScaled (13688575829333/10000000000000:ℚ) (19070083522708,19094048801779)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(3754906769201/10000000000000:ℚ), (941403342871/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(198455852499/10000000000000:ℚ), (99986052411/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2983/20000:ℚ) (198455852499,199972104822)) (right:=powerIntervalFromScaled (2983/20000:ℚ) (198455852499,199972104822)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(198455852499/5000000000000:ℚ), (99986052411/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-99986052411/2500000000000:ℚ), (-198455852499/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(8305126641849/2000000000000:ℚ), (41796776633283/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9993266898227/5000000000000:ℚ) (41525633209245,41640814281446)) (right:=powerIntervalFromScaled (5005709416423/2500000000000:ℚ) (41680861593951,41796776633283)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-96312609523/10000000000000:ℚ), (-94962276273/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(1705601773/2000000000:ℚ), (1708191800033/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(6261033196779/10000000000000:ℚ), (394518525919/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(3754906769201/5000000000000:ℚ), (941403342871/1250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(304191032587/400000000000:ℚ), (7627539352491/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(6231881849087/10000000000000:ℚ), (782162738859/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(3731285907/10000000000000:ℚ), (80414565617/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Lo : (3731285907/10000000000000 : ℝ)≤v72 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Lo
  simp only [zero_sub] at h72Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Lo]

theorem contact300Cell14HiSlope (p : ℝ) (hpI : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : contactRatioSlopeNumerator p (17337/20000 : ℝ)<0 := by
  have hCap : 0≤(1:ℝ)-(17337/20000 : ℝ) := by norm_num
  let v0 : ℝ := (17337/20000 : ℝ)
  have h0 : (⟨(17337/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17337/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(50/153:ℚ), (125/382:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(2663/20000:ℚ), (2663/20000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3229077749941/5000000000000:ℚ), (323092388047/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17337/20000:ℚ) (6458155499882,6461847760940)) (right:=powerIntervalFromScaled (17337/20000:ℚ) (6458155499882,6461847760940)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(13229077749941/5000000000000:ℚ), (1323092388047/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13743310576863/10000000000000:ℚ), (13749659373129/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13229077749941/5000000000000:ℚ) (13743310576863,13749031558822)) (right:=powerIntervalFromScaled (1323092388047/500000000000:ℚ) (13743937309586,13749659373129)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(20916257633/10000000000000:ℚ), (2108563177/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2663/20000:ℚ) (20916257633,21085631770)) (right:=powerIntervalFromScaled (2663/20000:ℚ) (20916257633,21085631770)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(20916257633/5000000000000:ℚ), (2108563177/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(83166354814021/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(83208187329287/10000000000000:ℚ), (83439432130831/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(4996292686989/2500000000000:ℚ), (5005366307257/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83208187329287/10000000000000:ℚ) (19985170747956,20003291315297)) (right:=powerIntervalFromScaled (83439432130831/10000000000000:ℚ) (20003304452321,20021465229028)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (14326036886041/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4773102095799/10000000000000:ℚ), (4775345628681/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13743310576863/5000000000000:ℚ), (13749659373129/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(3732577962349/5000000000000:ℚ), (3757073999151/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(22663/20000:ℚ), (22663/20000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(2704320319927/5000000000000:ℚ), (270559144957/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(8332127677723/10000000000000:ℚ), (333640749331/400000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(257/125:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(298005675717/400000000000:ℚ), (7454401293119/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17337/20000:ℚ) (7450141892925,7454401293119)) (right:=powerIntervalFromScaled (17337/20000:ℚ) (7450141892925,7454401293119)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(19227190894177/10000000000000:ℚ), (4817496454039/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13743310576863/10000000000000:ℚ) (19227190894177,19251660909431)) (right:=powerIntervalFromScaled (13749659373129/10000000000000:ℚ) (19245456954857,19269985816156)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(483273701133/1250000000000:ℚ), (3877010081269/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(31417585631/2000000000000:ℚ), (3958999581/250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2663/20000:ℚ) (157087928155,158359983240)) (right:=powerIntervalFromScaled (2663/20000:ℚ) (157087928155,158359983240)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(31417585631/1000000000000:ℚ), (3958999581/125000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-3958999581/125000000000:ℚ), (-31417585631/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(41519810869263/10000000000000:ℚ), (41790875153571/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4996292686989/2500000000000:ℚ) (41519810869263,41634964433708)) (right:=powerIntervalFromScaled (5005366307257/2500000000000:ℚ) (41674987907417,41790875153571)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-15256329923/2000000000000:ℚ), (-75178099323/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(8639291704863/10000000000000:ℚ), (173047114199/200000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(257974638623/400000000000:ℚ), (1625377033463/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(483273701133/625000000000:ℚ), (3877010081269/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(7807557317451/10000000000000:ℚ), (7830301812153/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(3252678221007/5000000000000:ℚ), (6531269410237/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(-40951722331/5000000000000:ℚ), (-1924154081/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Hi : v72≤(-1924154081/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Hi
  simp only [zero_sub] at h72Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Hi]

theorem contact300Cell14MidLower : (5562082647/5000000000 : ℝ)≤(contactRatioNumerator (382/125 : ℝ) (17177/20000 : ℝ))/(contactRatioGap (382/125 : ℝ) (17177/20000 : ℝ)) := by
  have hCap : 0≤(1:ℝ)-(17177/20000 : ℝ) := by norm_num
  let v0 : ℝ := (382/125 : ℝ)
  have h0 : (⟨(382/125:ℚ), (382/125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (382/125:ℚ)
  let v2 : ℝ := (17177/20000 : ℝ)
  have h2 : (⟨(17177/20000:ℚ), (17177/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17177/20000:ℚ)
  let v4 : ℝ := (0 : ℝ)
  have h4 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v6 : ℝ := (1 : ℝ)
  have h6 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v8 : ℝ := (2 : ℝ)
  have h8 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v10 : ℝ := (3 : ℝ)
  have h10 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(125/382:ℚ), (125/382:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v6 - v2
  have h14 : (⟨(2823/20000:ℚ), (2823/20000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h2) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ v0
  have h16 : (⟨(6281325943151/10000000000000:ℚ), (3140662971577/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17177/20000:ℚ) (6281325943151,6281325943154)) (right:=powerIntervalFromScaled (17177/20000:ℚ) (6281325943151,6281325943154)) h2 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 + v8
  have h18 : (⟨(26281325943151/10000000000000:ℚ), (13140662971577/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h8) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v18 ^ v12
  have h20 : (⟨(6859447523449/5000000000000:ℚ), (13718895046901/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26281325943151/10000000000000:ℚ) (13718895046898,13718895046901)) (right:=powerIntervalFromScaled (13140662971577/5000000000000:ℚ) (13718895046898,13718895046901)) h18 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(1260070317/500000000000:ℚ), (25201406343/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2823/20000:ℚ) (25201406340,25201406343)) (right:=powerIntervalFromScaled (2823/20000:ℚ) (25201406340,25201406343)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v8 * v22
  have h24 : (⟨(1260070317/250000000000:ℚ), (25201406343/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ v0
  have h26 : (⟨(83166354814021/10000000000000:ℚ), (10395794351753/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83166354814021,83166354814024)) (right:=powerIntervalFromScaled (2:ℚ) (83166354814021,83166354814024)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v24 + v26
  have h28 : (⟨(83216757626701/10000000000000:ℚ), (8321675762671/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h26) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 ^ v12
  have h30 : (⟨(20003965475161/10000000000000:ℚ), (4000793095033/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83216757626701/10000000000000:ℚ) (20003965475161,20003965475164)) (right:=powerIntervalFromScaled (8321675762671/1000000000000:ℚ) (20003965475162,20003965475165)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v10 ^ v12
  have h32 : (⟨(7163018443019/5000000000000:ℚ), (14326036886041/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14326036886038,14326036886041)) (right:=powerIntervalFromScaled (3:ℚ) (14326036886038,14326036886041)) h10 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v10
  have h34 : (⟨(4775345628679/10000000000000:ℚ), (4775345628681/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h10 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v8 * v20
  have h36 : (⟨(6859447523449/2500000000000:ℚ), (13718895046901/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h20) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 - v30
  have h38 : (⟨(7433824618631/10000000000000:ℚ), (7433824618641/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v8 - v2
  have h40 : (⟨(22823/20000:ℚ), (22823/20000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h8 h2) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v34 * v40
  have h42 : (⟨(5449385664167/10000000000000:ℚ), (544938566417/1000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v20 - v42
  have h44 : (⟨(1033688672841/1250000000000:ℚ), (4134754691367/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v38
  have h46 : (⟨(11124165294391/10000000000000:ℚ), (2224833058883/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h46Lo : (11124165294391/10000000000000 : ℝ)≤v46 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46] at h46Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h46Lo]

theorem contact300Cell14MidUpper (p : ℝ) (hpI : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : (contactRatioNumerator p (17177/20000 : ℝ))/(contactRatioGap p (17177/20000 : ℝ))≤(2793471701/2500000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(17177/20000 : ℝ) := by norm_num
  let v0 : ℝ := (17177/20000 : ℝ)
  have h0 : (⟨(17177/20000:ℚ), (17177/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17177/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(50/153:ℚ), (125/382:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(2823/20000:ℚ), (2823/20000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1569376003793/2500000000000:ℚ), (3140662971577/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17177/20000:ℚ) (6277504015172,6281325943154)) (right:=powerIntervalFromScaled (17177/20000:ℚ) (6277504015172,6281325943154)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(6569376003793/2500000000000:ℚ), (13140662971577/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13712574198903/10000000000000:ℚ), (13718895046901/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6569376003793/2500000000000:ℚ) (13712574198903,13718242183600)) (right:=powerIntervalFromScaled (13140662971577/5000000000000:ℚ) (13713225939377,13718895046901)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(25004806631/10000000000000:ℚ), (25201406343/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2823/20000:ℚ) (25004806631,25201406343)) (right:=powerIntervalFromScaled (2823/20000:ℚ) (25004806631,25201406343)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(25004806631/5000000000000:ℚ), (25201406343/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(83166354814021/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(83216364427283/10000000000000:ℚ), (83447663679977/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(4996453139021/2500000000000:ℚ), (20022111535241/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83216364427283/10000000000000:ℚ) (19985812556084,20003934546190)) (right:=powerIntervalFromScaled (83447663679977/10000000000000:ℚ) (20003949328200,20022111535241)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14319306287399/10000000000000:ℚ), (14326036886041/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4773102095799/10000000000000:ℚ), (4775345628681/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13712574198903/5000000000000:ℚ), (13718895046901/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(1480607372513/2000000000000:ℚ), (3725988768859/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(22823/20000:ℚ), (22823/20000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5446825456621/10000000000000:ℚ), (544938566417/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(8263188534733/10000000000000:ℚ), (206801739757/250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 / v36
  have h44 : (⟨(11088584866109/10000000000000:ℚ), (11173886803279/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h42 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h44Hi : v44≤(11173886803279/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44] at h44Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h44Hi]

theorem contact300Cell14Rate (p : ℝ) (hpI : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (t : ℝ) (htI : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t) : |contactRatioRate p t|≤(344683123/5000000000 : ℝ) := by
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
  have h8 : (⟨(50/153:ℚ), (125/382:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(2663/20000:ℚ), (2983/20000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := t ^ p
  have h12 : (⟨(305014295249/500000000000:ℚ), (323092388047/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17017/20000:ℚ) (6100285904980,6104228437226)) (right:=powerIntervalFromScaled (17337/20000:ℚ) (6458155499882,6461847760940)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v12 + v4
  have h14 : (⟨(1305014295249/500000000000:ℚ), (1323092388047/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h4) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(3420570862107/2500000000000:ℚ), (13749659373129/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1305014295249/500000000000:ℚ) (13682283448428,13687899292612)) (right:=powerIntervalFromScaled (1323092388047/500000000000:ℚ) (13743937309586,13749659373129)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v10 ^ p
  have h18 : (⟨(20916257633/10000000000000:ℚ), (7456459859/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2663/20000:ℚ) (20916257633,21085631770)) (right:=powerIntervalFromScaled (2983/20000:ℚ) (29599690399,29825839436)) h10 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(20916257633/5000000000000:ℚ), (7456459859/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(83166354814021/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83166354814021,83397260867291)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v20 + v22
  have h24 : (⟨(83208187329287/10000000000000:ℚ), (83456912546163/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h20 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 ^ v8
  have h26 : (⟨(4996292686989/2500000000000:ℚ), (5005709416423/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (83208187329287/10000000000000:ℚ) (19985170747956,20003291315297)) (right:=powerIntervalFromScaled (83456912546163/10000000000000:ℚ) (20004673851626,20022837665692)) h24 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v6 ^ v8
  have h28 : (⟨(14319306287399/10000000000000:ℚ), (14326036886041/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14326036886041)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 / v6
  have h30 : (⟨(4773102095799/10000000000000:ℚ), (4775345628681/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h28 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v16
  have h32 : (⟨(3420570862107/1250000000000:ℚ), (13749659373129/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h16) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v26
  have h34 : (⟨(1835432307791/2500000000000:ℚ), (3757073999151/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v4 - t
  have h36 : (⟨(22663/20000:ℚ), (22983/20000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 * v36
  have h38 : (⟨(2704320319927/5000000000000:ℚ), (5487588429199/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h36) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v16 - v38
  have h40 : (⟨(8194695019229/10000000000000:ℚ), (333640749331/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := p - v2
  have h42 : (⟨(257/125:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t ^ v42
  have h44 : (⟨(3584818654863/5000000000000:ℚ), (7454401293119/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17017/20000:ℚ) (7169637309726,7174270949316)) (right:=powerIntervalFromScaled (17337/20000:ℚ) (7450141892925,7454401293119)) htI h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v16 ^ v42
  have h46 : (⟨(2381508084329/1250000000000:ℚ), (4817496454039/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3420570862107/2500000000000:ℚ) (19052064674632,19075972225946)) (right:=powerIntervalFromScaled (13749659373129/10000000000000:ℚ) (19245456954857,19269985816156)) h16 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v46
  have h48 : (⟨(3720624072133/10000000000000:ℚ), (978161871223/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h46 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v10 ^ v42
  have h50 : (⟨(31417585631/2000000000000:ℚ), (99986052411/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2663/20000:ℚ) (157087928155,158359983240)) (right:=powerIntervalFromScaled (2983/20000:ℚ) (198455852499,199972104822)) h10 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 * v50
  have h52 : (⟨(31417585631/1000000000000:ℚ), (99986052411/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h50) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v0 - v52
  have h54 : (⟨(-99986052411/2500000000000:ℚ), (-31417585631/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v26 ^ v42
  have h56 : (⟨(41519810869263/10000000000000:ℚ), (41796776633283/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4996292686989/2500000000000:ℚ) (41519810869263,41634964433708)) (right:=powerIntervalFromScaled (5005709416423/2500000000000:ℚ) (41680861593951,41796776633283)) h26 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v54 / v56
  have h58 : (⟨(-96326115479/10000000000000:ℚ), (-3758374229/500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h56 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v48 + v30
  have h60 : (⟨(2123431541983/2500000000000:ℚ), (8687993113573/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_add h48 h30) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v60 * v34
  have h62 : (⟨(311793188443/500000000000:ℚ), (3264143303181/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h34) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v4 * v48
  have h64 : (⟨(3720624072133/5000000000000:ℚ), (978161871223/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h48) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v64 - v58
  have h66 : (⟨(3758207814423/5000000000000:ℚ), (7921621085263/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h58) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v40 * v66
  have h68 : (⟨(1231894674323/2000000000000:ℚ), (6607438987009/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h40 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v62 - v68
  have h70 : (⟨(-371575218149/10000000000000:ℚ), (368813234747/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h62 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v34
  have h72 : (⟨(1347524702593/2500000000000:ℚ), (5646242014039/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h34) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-344683122909/5000000000000:ℚ), (342121033141/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h74Lo : (-344683122909/5000000000000 : ℝ)≤v74 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.1
  have h74Hi : v74≤(342121033141/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72,v74] at h74Lo h74Hi
  simp only [zero_sub] at h74Lo h74Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  apply abs_le.mpr
  exact ⟨by nlinarith only [h74Lo],by nlinarith only [h74Hi]⟩

theorem contact300Cell14 (p : ℝ) (hpI : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    ∃ t∈Ioo (17017/20000 : ℝ) (17337/20000 : ℝ), IsLocalMax (cyclicRatio p) t ∧
      (5562082647/5000000000 : ℝ)≤cyclicRatio p t ∧ cyclicRatio p t≤(5589700867/5000000000 : ℝ) := by
  have hp0 : (382/125 : ℝ)≤p := by simpa using hpI.1
  have hp : 1<p := by linarith only [hp0]
  have hLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p (((17017/20000 : ℝ)+(17337/20000 : ℝ))/2) := by
    have a := contact300Cell14MidLower
    have b := cyclicRatio_monotone_exponent (by norm_num : 1<(382/125 : ℝ)) hp0
      (show (17177/20000 : ℝ)∈Icc (1/2:ℝ) 2 by constructor <;> norm_num)
    have midpoint : ((17017/20000 : ℝ)+(17337/20000 : ℝ))/2=(17177/20000 : ℝ) := by norm_num
    rw [midpoint]
    rw [contactRatio_eq (by norm_num : 1<(382/125 : ℝ)) (by norm_num : 0≤(17177/20000 : ℝ)) (by norm_num : (17177/20000 : ℝ)≤2)] at b
    exact a.trans b
  have hU : cyclicRatio p (((17017/20000 : ℝ)+(17337/20000 : ℝ))/2)≤(2793471701/2500000000 : ℝ) := by
    have midpoint : ((17017/20000 : ℝ)+(17337/20000 : ℝ))/2=(17177/20000 : ℝ) := by norm_num
    rw [midpoint,contactRatio_eq hp (by norm_num : 0≤(17177/20000 : ℝ)) (by norm_num : (17177/20000 : ℝ)≤2)]
    exact contact300Cell14MidUpper p hpI
  refine contact_of_certified_scalar_bounds (speed := (344683123/5000000000 : ℝ)) hp (by norm_num) (by norm_num) (by norm_num)
    (contact300Cell14LoSlope p hpI) (contact300Cell14HiSlope p hpI) hLo hU ?_ (by norm_num)
  intro s hs
  apply contact300Cell14Rate p hpI s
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

def moving300BernsteinCell14CertifiedGain : Fin 12 → Fin 7 → Fin 3 → ℚ := ![![![(987187339/5000000000:ℚ),(987187339/5000000000:ℚ),(2286884431/10000000000:ℚ)],![(987187339/5000000000:ℚ),(2286884431/10000000000:ℚ),(987187339/5000000000:ℚ)],![(1175789/1250000000:ℚ),(14657037/1250000000:ℚ),(14657037/1250000000:ℚ)],![(2286884431/10000000000:ℚ),(987187339/5000000000:ℚ),(987187339/5000000000:ℚ)],![(14657037/1250000000:ℚ),(1175789/1250000000:ℚ),(14657037/1250000000:ℚ)],![(14657037/1250000000:ℚ),(14657037/1250000000:ℚ),(1175789/1250000000:ℚ)],![(464552017/5000000000:ℚ),(464552017/5000000000:ℚ),(464552017/5000000000:ℚ)]],![![(188784513/1000000000:ℚ),(188784513/1000000000:ℚ),(2177109629/10000000000:ℚ)],![(188784513/1000000000:ℚ),(2177109629/10000000000:ℚ),(188784513/1000000000:ℚ)],![(7141377/5000000000:ℚ),(36967867/2500000000:ℚ),(36967867/2500000000:ℚ)],![(2177109629/10000000000:ℚ),(188784513/1000000000:ℚ),(188784513/1000000000:ℚ)],![(36967867/2500000000:ℚ),(7141377/5000000000:ℚ),(36967867/2500000000:ℚ)],![(36967867/2500000000:ℚ),(36967867/2500000000:ℚ),(7141377/5000000000:ℚ)],![(828044027/10000000000:ℚ),(828044027/10000000000:ℚ),(828044027/10000000000:ℚ)]],![![(180622469/1000000000:ℚ),(180622469/1000000000:ℚ),(2074177531/10000000000:ℚ)],![(180622469/1000000000:ℚ),(2074177531/10000000000:ℚ),(180622469/1000000000:ℚ)],![(10346481/5000000000:ℚ),(11387929/625000000:ℚ),(11387929/625000000:ℚ)],![(2074177531/10000000000:ℚ),(180622469/1000000000:ℚ),(180622469/1000000000:ℚ)],![(11387929/625000000:ℚ),(10346481/5000000000:ℚ),(11387929/625000000:ℚ)],![(11387929/625000000:ℚ),(11387929/625000000:ℚ),(10346481/5000000000:ℚ)],![(741116841/10000000000:ℚ),(741116841/10000000000:ℚ),(741116841/10000000000:ℚ)]],![![(1729175611/10000000000:ℚ),(1729175611/10000000000:ℚ),(988784103/5000000000:ℚ)],![(1729175611/10000000000:ℚ),(988784103/5000000000:ℚ),(1729175611/10000000000:ℚ)],![(1808449/625000000:ℚ),(55159807/2500000000:ℚ),(55159807/2500000000:ℚ)],![(988784103/5000000000:ℚ),(1729175611/10000000000:ℚ),(1729175611/10000000000:ℚ)],![(55159807/2500000000:ℚ),(1808449/625000000:ℚ),(55159807/2500000000:ℚ)],![(55159807/2500000000:ℚ),(55159807/2500000000:ℚ),(1808449/625000000:ℚ)],![(41621041/625000000:ℚ),(41621041/625000000:ℚ),(41621041/625000000:ℚ)]],![![(102703649/625000000:ℚ),(102703649/625000000:ℚ),(235851/1250000:ℚ)],![(102703649/625000000:ℚ),(235851/1250000:ℚ),(102703649/625000000:ℚ)],![(19674587/5000000000:ℚ),(263580537/10000000000:ℚ),(263580537/10000000000:ℚ)],![(235851/1250000:ℚ),(102703649/625000000:ℚ),(102703649/625000000:ℚ)],![(263580537/10000000000:ℚ),(19674587/5000000000:ℚ),(263580537/10000000000:ℚ)],![(263580537/10000000000:ℚ),(263580537/10000000000:ℚ),(19674587/5000000000:ℚ)],![(300292497/5000000000:ℚ),(300292497/5000000000:ℚ),(300292497/5000000000:ℚ)]],![![(1558377507/10000000000:ℚ),(1558377507/10000000000:ℚ),(360292969/2000000000:ℚ)],![(1558377507/10000000000:ℚ),(360292969/2000000000:ℚ),(1558377507/10000000000:ℚ)],![(418543/80000000:ℚ),(311469049/10000000000:ℚ),(311469049/10000000000:ℚ)],![(360292969/2000000000:ℚ),(1558377507/10000000000:ℚ),(1558377507/10000000000:ℚ)],![(311469049/10000000000:ℚ),(418543/80000000:ℚ),(311469049/10000000000:ℚ)],![(311469049/10000000000:ℚ),(311469049/10000000000:ℚ),(418543/80000000:ℚ)],![(527082443/10000000000:ℚ),(527082443/10000000000:ℚ),(527082443/10000000000:ℚ)]],![![(368752303/2500000000:ℚ),(368752303/2500000000:ℚ),(1721144089/10000000000:ℚ)],![(368752303/2500000000:ℚ),(1721144089/10000000000:ℚ),(368752303/2500000000:ℚ)],![(2133351/312500000:ℚ),(182382173/5000000000:ℚ),(182382173/5000000000:ℚ)],![(1721144089/10000000000:ℚ),(368752303/2500000000:ℚ),(368752303/2500000000:ℚ)],![(182382173/5000000000:ℚ),(2133351/312500000:ℚ),(182382173/5000000000:ℚ)],![(182382173/5000000000:ℚ),(182382173/5000000000:ℚ),(2133351/312500000:ℚ)],![(452527827/10000000000:ℚ),(452527827/10000000000:ℚ),(452527827/10000000000:ℚ)]],![![(278706061/2000000000:ℚ),(278706061/2000000000:ℚ),(822742139/5000000000:ℚ)],![(278706061/2000000000:ℚ),(822742139/5000000000:ℚ),(278706061/2000000000:ℚ)],![(17532649/2000000000:ℚ),(423941831/10000000000:ℚ),(423941831/10000000000:ℚ)],![(822742139/5000000000:ℚ),(278706061/2000000000:ℚ),(278706061/2000000000:ℚ)],![(423941831/10000000000:ℚ),(17532649/2000000000:ℚ),(423941831/10000000000:ℚ)],![(423941831/10000000000:ℚ),(423941831/10000000000:ℚ),(17532649/2000000000:ℚ)],![(385771869/10000000000:ℚ),(385771869/10000000000:ℚ),(385771869/10000000000:ℚ)]],![![(1314253493/10000000000:ℚ),(1314253493/10000000000:ℚ),(393527543/2500000000:ℚ)],![(1314253493/10000000000:ℚ),(393527543/2500000000:ℚ),(1314253493/10000000000:ℚ)],![(22201043/2000000000:ℚ),(244741049/5000000000:ℚ),(244741049/5000000000:ℚ)],![(393527543/2500000000:ℚ),(1314253493/10000000000:ℚ),(1314253493/10000000000:ℚ)],![(244741049/5000000000:ℚ),(22201043/2000000000:ℚ),(244741049/5000000000:ℚ)],![(244741049/5000000000:ℚ),(244741049/5000000000:ℚ),(22201043/2000000000:ℚ)],![(40844923/1250000000:ℚ),(40844923/1250000000:ℚ),(40844923/1250000000:ℚ)]],![![(618715677/5000000000:ℚ),(618715677/5000000000:ℚ),(60270723/400000000:ℚ)],![(618715677/5000000000:ℚ),(60270723/400000000:ℚ),(618715677/5000000000:ℚ)],![(13881391/1000000000:ℚ),(561856089/10000000000:ℚ),(561856089/10000000000:ℚ)],![(60270723/400000000:ℚ),(618715677/5000000000:ℚ),(618715677/5000000000:ℚ)],![(561856089/10000000000:ℚ),(13881391/1000000000:ℚ),(561856089/10000000000:ℚ)],![(561856089/10000000000:ℚ),(561856089/10000000000:ℚ),(13881391/1000000000:ℚ)],![(275111993/10000000000:ℚ),(275111993/10000000000:ℚ),(275111993/10000000000:ℚ)]],![![(1163261021/10000000000:ℚ),(1163261021/10000000000:ℚ),(1443179561/10000000000:ℚ)],![(1163261021/10000000000:ℚ),(1443179561/10000000000:ℚ),(1163261021/10000000000:ℚ)],![(171613343/10000000000:ℚ),(320752539/5000000000:ℚ),(320752539/5000000000:ℚ)],![(1443179561/10000000000:ℚ),(1163261021/10000000000:ℚ),(1163261021/10000000000:ℚ)],![(320752539/5000000000:ℚ),(171613343/10000000000:ℚ),(320752539/5000000000:ℚ)],![(320752539/5000000000:ℚ),(320752539/5000000000:ℚ),(171613343/10000000000:ℚ)],![(229862377/10000000000:ℚ),(229862377/10000000000:ℚ),(229862377/10000000000:ℚ)]],![![(1091889281/10000000000:ℚ),(1091889281/10000000000:ℚ),(345772197/2500000000:ℚ)],![(1091889281/10000000000:ℚ),(345772197/2500000000:ℚ),(1091889281/10000000000:ℚ)],![(41980983/2000000000:ℚ),(182203623/2500000000:ℚ),(182203623/2500000000:ℚ)],![(345772197/2500000000:ℚ),(1091889281/10000000000:ℚ),(1091889281/10000000000:ℚ)],![(182203623/2500000000:ℚ),(41980983/2000000000:ℚ),(182203623/2500000000:ℚ)],![(182203623/2500000000:ℚ),(182203623/2500000000:ℚ),(41980983/2000000000:ℚ)],![(88096953/5000000000:ℚ),(88096953/5000000000:ℚ),(88096953/5000000000:ℚ)]]]

private def moving300BernsteinCell14CertifiedMean : Fin 7 → Fin 3 → ℚ :=
  ![![(121206440407/1440000000000:ℚ),(121206440407/1440000000000:ℚ),(93691340743/960000000000:ℚ)],![(121206440407/1440000000000:ℚ),(93691340743/960000000000:ℚ),(121206440407/1440000000000:ℚ)],![(-2135825719/960000000000:ℚ),(-18867333881/1440000000000:ℚ),(-18867333881/1440000000000:ℚ)],![(93691340743/960000000000:ℚ),(121206440407/1440000000000:ℚ),(121206440407/1440000000000:ℚ)],![(-18867333881/1440000000000:ℚ),(-2135825719/960000000000:ℚ),(-18867333881/1440000000000:ℚ)],![(-18867333881/1440000000000:ℚ),(-18867333881/1440000000000:ℚ),(-2135825719/960000000000:ℚ)],![(92999716757/2880000000000:ℚ),(92999716757/2880000000000:ℚ),(92999716757/2880000000000:ℚ)]]

private theorem moving300BernsteinCell14CertifiedMeanEq : movingBernsteinMeanGainQ moving300BernsteinCell14CertifiedGain = moving300BernsteinCell14CertifiedMean := by
  have entry : ∀ r j, movingBernsteinMeanGainQ moving300BernsteinCell14CertifiedGain r j = moving300BernsteinCell14CertifiedMean r j := by decide +kernel
  exact funext fun r ↦ funext (entry r)

private def moving300BernsteinCell14CertifiedLeft : Fin 8 → Fin 8 → ℤ :=
  ![![(297419512:ℤ),(0:ℤ),(-212407:ℤ),(-85185999:ℤ),(-143333013:ℤ),(-212407:ℤ),(-143333013:ℤ),(-85185999:ℤ)],![(0:ℤ),(1292778284:ℤ),(654106998:ℤ),(-143120606:ℤ),(893261373:ℤ),(638671286:ℤ),(399516911:ℤ),(143120606:ℤ)],![(-212407:ℤ),(654106998:ℤ),(933467092:ℤ),(212407:ℤ),(279360094:ℤ),(713605777:ℤ),(219861314:ℤ),(0:ℤ)],![(-85185999:ℤ),(-143120606:ℤ),(212407:ℤ),(297419512:ℤ),(212407:ℤ),(-143120606:ℤ),(0:ℤ),(-85185999:ℤ)],![(-143333013:ℤ),(893261373:ℤ),(279360094:ℤ),(212407:ℤ),(918031380:ℤ),(459015690:ℤ),(204425603:ℤ),(143120606:ℤ)],![(-212407:ℤ),(638671286:ℤ),(713605777:ℤ),(-143120606:ℤ),(459015690:ℤ),(918031380:ℤ),(24770007:ℤ),(143333013:ℤ)],![(-143333013:ℤ),(399516911:ℤ),(219861314:ℤ),(0:ℤ),(204425603:ℤ),(24770007:ℤ),(424286917:ℤ),(143333013:ℤ)],![(-85185999:ℤ),(143120606:ℤ),(0:ℤ),(-85185999:ℤ),(143120606:ℤ),(143333013:ℤ),(143333013:ℤ),(297419512:ℤ)]]

private theorem moving300BernsteinCell14CertifiedLeftSymmetric : ∀ i j, moving300BernsteinCell14CertifiedLeft i j=moving300BernsteinCell14CertifiedLeft j i := by decide +kernel

private theorem moving300BernsteinCell14CertifiedLeftRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell14CertifiedGain (17017/20000:ℚ) (17017/20000:ℚ) i j-(moving300BernsteinCell14CertifiedLeft i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell14CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell14CertifiedLeftChecked :
    check 8 (fun i j => moving300BernsteinCell14CertifiedLeft i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell14CertifiedMiddle : Fin 8 → Fin 8 → ℤ :=
  ![![(295065847:ℤ),(0:ℤ),(-4680988:ℤ),(-84009167:ℤ),(-144669133:ℤ),(-4680988:ℤ),(-144669133:ℤ),(-84009167:ℤ)],![(0:ℤ),(1292185537:ℤ),(653401969:ℤ),(-139988145:ℤ),(889946989:ℤ),(638783568:ℤ),(402238548:ℤ),(139988145:ℤ)],![(-4680988:ℤ),(653401969:ℤ),(931218486:ℤ),(4680988:ℤ),(277816517:ℤ),(709463464:ℤ),(221755022:ℤ),(0:ℤ)],![(-84009167:ℤ),(-139988145:ℤ),(4680988:ℤ),(295065847:ℤ),(4680988:ℤ),(-139988145:ℤ),(0:ℤ),(-84009167:ℤ)],![(-144669133:ℤ),(889946989:ℤ),(277816517:ℤ),(4680988:ℤ),(916600085:ℤ),(458300042:ℤ),(207136621:ℤ),(139988145:ℤ)],![(-4680988:ℤ),(638783568:ℤ),(709463464:ℤ),(-139988145:ℤ),(458300042:ℤ),(916600085:ℤ),(26653096:ℤ),(144669133:ℤ)],![(-144669133:ℤ),(402238548:ℤ),(221755022:ℤ),(0:ℤ),(207136621:ℤ),(26653096:ℤ),(428891643:ℤ),(144669133:ℤ)],![(-84009167:ℤ),(139988145:ℤ),(0:ℤ),(-84009167:ℤ),(139988145:ℤ),(144669133:ℤ),(144669133:ℤ),(295065847:ℤ)]]

private theorem moving300BernsteinCell14CertifiedMiddleSymmetric : ∀ i j, moving300BernsteinCell14CertifiedMiddle i j=moving300BernsteinCell14CertifiedMiddle j i := by decide +kernel

private theorem moving300BernsteinCell14CertifiedMiddleRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell14CertifiedGain (17017/20000:ℚ) (17337/20000:ℚ) i j-(moving300BernsteinCell14CertifiedMiddle i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell14CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell14CertifiedMiddleChecked :
    check 8 (fun i j => moving300BernsteinCell14CertifiedMiddle i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell14CertifiedRight : Fin 8 → Fin 8 → ℤ :=
  ![![(292742970:ℤ),(0:ℤ),(-9102247:ℤ),(-82847728:ℤ),(-146006391:ℤ),(-9102247:ℤ),(-146006391:ℤ),(-82847728:ℤ)],![(0:ℤ),(1291749069:ℤ),(652773940:ℤ),(-136904144:ℤ),(886746928:ℤ),(638975129:ℤ),(405002141:ℤ),(136904144:ℤ)],![(-9102247:ℤ),(652773940:ℤ),(929123881:ℤ),(9102247:ℤ),(276349940:ℤ),(705434334:ℤ),(223689547:ℤ),(0:ℤ)],![(-82847728:ℤ),(-136904144:ℤ),(9102247:ℤ),(292742970:ℤ),(9102247:ℤ),(-136904144:ℤ),(0:ℤ),(-82847728:ℤ)],![(-146006391:ℤ),(886746928:ℤ),(276349940:ℤ),(9102247:ℤ),(915325069:ℤ),(457662534:ℤ),(209890735:ℤ),(136904144:ℤ)],![(-9102247:ℤ),(638975129:ℤ),(705434334:ℤ),(-136904144:ℤ),(457662534:ℤ),(915325069:ℤ),(28578141:ℤ),(146006391:ℤ)],![(-146006391:ℤ),(405002141:ℤ),(223689547:ℤ),(0:ℤ),(209890735:ℤ),(28578141:ℤ),(433580282:ℤ),(146006391:ℤ)],![(-82847728:ℤ),(136904144:ℤ),(0:ℤ),(-82847728:ℤ),(136904144:ℤ),(146006391:ℤ),(146006391:ℤ),(292742970:ℤ)]]

private theorem moving300BernsteinCell14CertifiedRightSymmetric : ∀ i j, moving300BernsteinCell14CertifiedRight i j=moving300BernsteinCell14CertifiedRight j i := by decide +kernel

private theorem moving300BernsteinCell14CertifiedRightRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell14CertifiedGain (17337/20000:ℚ) (17337/20000:ℚ) i j-(moving300BernsteinCell14CertifiedRight i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell14CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell14CertifiedRightChecked :
    check 8 (fun i j => moving300BernsteinCell14CertifiedRight i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

theorem moving300BernsteinCell14CertifiedControls (Z : Triple) (hZ : averageOffDiagonal Z=0) :
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell14CertifiedGain i r j:ℝ)) ((17017/20000:ℚ):ℚ) ((17017/20000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell14CertifiedGain i r j:ℝ)) ((17017/20000:ℚ):ℚ) ((17337/20000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell14CertifiedGain i r j:ℝ)) ((17337/20000:ℚ):ℚ) ((17337/20000:ℚ):ℚ) Z := by
  refine ⟨?_,?_,?_⟩
  · exact movingBernsteinControl_of_rational moving300BernsteinCell14CertifiedGain (17017/20000:ℚ) (17017/20000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell14CertifiedLeft moving300BernsteinCell14CertifiedLeftSymmetric moving300BernsteinCell14CertifiedLeftRounding moving300BernsteinCell14CertifiedLeftChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell14CertifiedGain (17017/20000:ℚ) (17337/20000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell14CertifiedMiddle moving300BernsteinCell14CertifiedMiddleSymmetric moving300BernsteinCell14CertifiedMiddleRounding moving300BernsteinCell14CertifiedMiddleChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell14CertifiedGain (17337/20000:ℚ) (17337/20000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell14CertifiedRight moving300BernsteinCell14CertifiedRightSymmetric moving300BernsteinCell14CertifiedRightRounding moving300BernsteinCell14CertifiedRightChecked

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell14Weight0Corner0 : MinorBoxPowers := ⟨⟨(5741960706337,5746126334231),(5741960706337,5746126334231)⟩,⟨(9548053973264,9548631214034),(9548053973264,9548631214034)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(8120440777765,8126823213369),(8120440777765,8126823213369)⟩,⟨(48673610825061,48693311773238),(48690575844107,48710287999619)⟩⟩
private theorem minor300Cell14Weight0Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (805977053/5000000000 : ℝ)≤minorWeight p (50051/60000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (50051/60000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((805977053/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight0Corner0.range
    (RatInterval.point (50051/60000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight0Corner1 : MinorBoxPowers := ⟨⟨(5741960706337,5746126334231),(5741960706337,5746126334231)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(8382840517814,8388422445547),(8382840517814,8388422445547)⟩,⟨(51608538088226,51630199960380),(51626056353865,51647730061273)⟩⟩
private theorem minor300Cell14Weight0Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (805977053/5000000000 : ℝ)≤minorWeight p (50051/60000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (50051/60000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((805977053/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight0Corner1.range
    (RatInterval.point (50051/60000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight0Corner2 : MinorBoxPowers := ⟨⟨(6845688352517,6849080413096),(6845688352517,6849080413096)⟩,⟨(9548053973264,9548631214034),(9548053973264,9548631214034)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(8630382329574,8635180731950),(8630382329574,8635180731950)⟩,⟨(52212851551815,52234922570733),(52227786491046,52249867644322)⟩⟩
private theorem minor300Cell14Weight0Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (805977053/5000000000 : ℝ)≤minorWeight p (53011/60000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53011/60000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((805977053/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight0Corner2.range
    (RatInterval.point (53011/60000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight0Corner3 : MinorBoxPowers := ⟨⟨(6845688352517,6849080413096),(6845688352517,6849080413096)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(8909260058232,8913143792039),(8909260058232,8913143792039)⟩,⟨(55230355688216,55254496069556),(55245785088886,55269936161920)⟩⟩
private theorem minor300Cell14Weight0Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (805977053/5000000000 : ℝ)≤minorWeight p (53011/60000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53011/60000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((805977053/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight0Corner3.range
    (RatInterval.point (53011/60000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight0 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (805977053/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight0Corner0Sound p hp) (minor300Cell14Weight0Corner1Sound p hp) (minor300Cell14Weight0Corner2Sound p hp) (minor300Cell14Weight0Corner3Sound p hp)

private def minor300Cell14Weight1Corner0 : MinorBoxPowers := ⟨⟨(9548053973264,9548631214034),(9548053973264,9548631214034)⟩,⟨(9548053973264,9548631214034),(9548053973264,9548631214034)⟩,⟨(6845688352517,6849080413096),(6845688352517,6849080413096)⟩,⟨(9684669591959,9685840627464),(9684669591959,9685840627464)⟩,⟨(49263909166615,49284000960256),(49278352689789,49298454069478)⟩⟩
private theorem minor300Cell14Weight1Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1867098879/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (53011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (53011/60000:ℚ))
  have h0 : (((1867098879/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (53011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight1Corner1 : MinorBoxPowers := ⟨⟨(9548053973264,9548631214034),(9548053973264,9548631214034)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(6845688352517,6849080413096),(6845688352517,6849080413096)⟩,⟨(9997615016098,9997624014971),(9997615016098,9997624014971)⟩,⟨(52212851551815,52234922570733),(52227786491046,52249867644322)⟩⟩
private theorem minor300Cell14Weight1Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1867098879/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (53011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (53011/60000:ℚ))
  have h0 : (((1867098879/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (53011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight1Corner2 : MinorBoxPowers := ⟨⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(9548053973264,9548631214034),(9548053973264,9548631214034)⟩,⟨(6845688352517,6849080413096),(6845688352517,6849080413096)⟩,⟨(9997615016098,9997624014971),(9997615016098,9997624014971)⟩,⟨(52212851551815,52234922570733),(52227786491046,52249867644322)⟩⟩
private theorem minor300Cell14Weight1Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1867098879/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (53011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (53011/60000:ℚ))
  have h0 : (((1867098879/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (53011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight1Corner3 : MinorBoxPowers := ⟨⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(10465505857642,10466129143649),(10465505857642,10466129143649)⟩,⟨(6845688352517,6849080413096),(6845688352517,6849080413096)⟩,⟨(10319443586682,10320672797462),(10319443586682,10320672797462)⟩,⟨(55230355688216,55254496069556),(55245785088886,55269936161920)⟩⟩
private theorem minor300Cell14Weight1Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1867098879/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (53011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (53011/60000:ℚ))
  have h0 : (((1867098879/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (53011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight1 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1867098879/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight1Corner0Sound p hp) (minor300Cell14Weight1Corner1Sound p hp) (minor300Cell14Weight1Corner2Sound p hp) (minor300Cell14Weight1Corner3Sound p hp)

private theorem minor300Cell14Weight2First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (10849/60000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (10849/60000 : ℝ)
  have h2 : (⟨(10849/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10849/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2277759481/2500000000000:ℚ), (53718110737/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6089/60000:ℚ) (9111037924,9194799756)) (right:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(39706242576721/5000000000000:ℚ), (79628154798341/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) (right:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39710798095683/5000000000000:ℚ), (39840936454539/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41934602789041/5000000000000:ℚ), (84462785283623/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53351874641/10000000000000:ℚ), (53718110737/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) (right:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(216395203543/10000000000000:ℚ), (218095529593/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(83651110048489/10000000000000:ℚ), (1053079876001/125000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (83651110048489/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight2Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((10849/60000 : ℝ)^p+(197/100 : ℝ)^p) (10849/60000 : ℝ) := by
  let v0 : ℝ := (10849/60000 : ℝ)
  have h0 : (⟨(10849/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10849/60000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(53351874641/10000000000000:ℚ), (53718110737/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) (right:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(39706242576721/5000000000000:ℚ), (79628154798341/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) (right:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79465837028083/10000000000000:ℚ), (39840936454539/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16783184780331/2000000000000:ℚ), (84462785283623/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(216395203543/10000000000000:ℚ), (218095529593/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(41848914186031/5000000000000:ℚ), (1053079876001/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (41848914186031/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight2Data : MinorBoxPowers := ⟨⟨(53351874641,53718110737),(53351874641,53718110737)⟩,⟨(53351874641,53718110737),(53351874641,53718110737)⟩,⟨(79412485153442,79628154798341),(79412485153442,79628154798341)⟩,⟨(266284282400,269952668600),(266284282400,269952668600)⟩,⟨(320838763743192,321123439525852),(322300641854558,322586989741236)⟩⟩

theorem minor300Cell14Weight2 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(8413967/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight2First p hp y hy)
  have boundY : minorWeight p (10849/60000 : ℝ) y (197/100 : ℝ)≤minorWeight p (10849/60000 : ℝ) (10849/60000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (10849/60000 : ℝ) y,minorWeight_swap p (10849/60000 : ℝ) (10849/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(10849/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (10849/60000:ℚ)) (RatInterval.point_contains (10849/60000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor300Cell14Weight2Data.range (RatInterval.point (10849/60000:ℚ)) (RatInterval.point (10849/60000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((8413967/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight3First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6089/60000 : ℝ)^p) (10849/60000 : ℝ) := by
  let v0 : ℝ := (6089/60000 : ℝ)
  have h0 : (⟨(6089/60000:ℚ), (6089/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6089/60000:ℚ)
  let v2 : ℝ := (10849/60000 : ℝ)
  have h2 : (⟨(10849/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10849/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(39706242576721/5000000000000:ℚ), (87284650246357/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) (right:=powerIntervalFromScaled (203/100:ℚ) (87037797346498,87284650246357)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2277759481/2500000000000:ℚ), (2298699939/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6089/60000:ℚ) (9111037924,9194799756)) (right:=powerIntervalFromScaled (6089/60000:ℚ) (9111037924,9194799756)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39710798095683/5000000000000:ℚ), (87293845046113/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41934602789041/5000000000000:ℚ), (1156643446861/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53351874641/10000000000000:ℚ), (53718110737/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) (right:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(216395203543/10000000000000:ℚ), (218095529593/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(83651110048489/10000000000000:ℚ), (92315080545337/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (83651110048489/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight3Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((10849/60000 : ℝ)^p+(6089/60000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (10849/60000 : ℝ)
  have h0 : (⟨(10849/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10849/60000:ℚ)
  let v2 : ℝ := (6089/60000 : ℝ)
  have h2 : (⟨(6089/60000:ℚ), (6089/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6089/60000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53351874641/10000000000000:ℚ), (53718110737/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) (right:=powerIntervalFromScaled (10849/60000:ℚ) (53351874641,53718110737)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2277759481/2500000000000:ℚ), (2298699939/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6089/60000:ℚ) (9111037924,9194799756)) (right:=powerIntervalFromScaled (6089/60000:ℚ) (9111037924,9194799756)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(12492582513/2000000000000:ℚ), (62912910493/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(16490208917/2500000000000:ℚ), (66687685123/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(39706242576721/5000000000000:ℚ), (79628154798341/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) (right:=powerIntervalFromScaled (197/100:ℚ) (79412485153442,79628154798341)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(8052425994559/250000000000:ℚ), (64658061696253/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-323224347645597/10000000000000:ℚ), (-322030352097237/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-322030352097237/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight3Data : MinorBoxPowers := ⟨⟨(53351874641,53718110737),(53351874641,53718110737)⟩,⟨(79412485153442,79628154798341),(79412485153442,79628154798341)⟩,⟨(9111037924,9194799756),(9111037924,9194799756)⟩,⟨(3348165877945,3362018875117),(3348165877945,3362018875117)⟩,⟨(320540229310848,320824563837642),(321999651683942,322285655157427)⟩⟩

theorem minor300Cell14Weight3 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6089/60000 : ℝ)^p) : minorWeight p x y z≤(5244301/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6089/60000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight3First p hp y hy)
  have boundY : minorWeight p (10849/60000 : ℝ) y (6089/60000 : ℝ)≤minorWeight p (10849/60000 : ℝ) (197/100 : ℝ) (6089/60000 : ℝ) := by
    rw [minorWeight_swap p (10849/60000 : ℝ) y,minorWeight_swap p (10849/60000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(10849/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (10849/60000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (6089/60000:ℚ))
  have exactUpper : ((minor300Cell14Weight3Data.range (RatInterval.point (10849/60000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (6089/60000:ℚ))).hi:ℝ)≤
      (((5244301/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight4Corner0 : MinorBoxPowers := ⟨⟨(12885061557945,12889337333811),(12885061557945,12889337333811)⟩,⟨(12885061557945,12889337333811),(12885061557945,12889337333811)⟩,⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(11914634409757,11922543220854),(11914634409757,11922543220854)⟩,⟨(114911023148770,114982788482508),(115004423815301,115076271388632)⟩⟩
private theorem minor300Cell14Weight4Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (464552017/5000000000 : ℝ)≤minorWeight p (65189/60000 : ℝ) (65189/60000 : ℝ) (71749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (65189/60000:ℚ))
    (RatInterval.point_contains (65189/60000:ℚ)) (RatInterval.point_contains (71749/60000:ℚ))
  have h0 : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight4Corner0.range
    (RatInterval.point (65189/60000:ℚ)) (RatInterval.point (65189/60000:ℚ))
    (RatInterval.point (71749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight4Corner1 : MinorBoxPowers := ⟨⟨(12885061557945,12889337333811),(12885061557945,12889337333811)⟩,⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(13184212075493,13198024522479),(13184212075493,13198024522479)⟩,⟨(135167033930803,135257064868187),(135305285262520,135395443679090)⟩⟩
private theorem minor300Cell14Weight4Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (464552017/5000000000 : ℝ)≤minorWeight p (65189/60000 : ℝ) (71749/60000 : ℝ) (71749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (65189/60000:ℚ))
    (RatInterval.point_contains (71749/60000:ℚ)) (RatInterval.point_contains (71749/60000:ℚ))
  have h0 : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight4Corner1.range
    (RatInterval.point (65189/60000:ℚ)) (RatInterval.point (71749/60000:ℚ))
    (RatInterval.point (71749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight4Corner2 : MinorBoxPowers := ⟨⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(12885061557945,12889337333811),(12885061557945,12889337333811)⟩,⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(13184212075493,13198024522479),(13184212075493,13198024522479)⟩,⟨(135167033930803,135257064868187),(135305285262520,135395443679090)⟩⟩
private theorem minor300Cell14Weight4Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (464552017/5000000000 : ℝ)≤minorWeight p (71749/60000 : ℝ) (65189/60000 : ℝ) (71749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (71749/60000:ℚ))
    (RatInterval.point_contains (65189/60000:ℚ)) (RatInterval.point_contains (71749/60000:ℚ))
  have h0 : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight4Corner2.range
    (RatInterval.point (71749/60000:ℚ)) (RatInterval.point (65189/60000:ℚ))
    (RatInterval.point (71749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight4Corner3 : MinorBoxPowers := ⟨⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(17272015696428,17284375090058),(17272015696428,17284375090058)⟩,⟨(14589071059472,14609957629786),(14589071059472,14609957629786)⟩,⟨(156724859914383,156835184454915),(156912503638613,157023008313535)⟩⟩
private theorem minor300Cell14Weight4Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (464552017/5000000000 : ℝ)≤minorWeight p (71749/60000 : ℝ) (71749/60000 : ℝ) (71749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (71749/60000:ℚ))
    (RatInterval.point_contains (71749/60000:ℚ)) (RatInterval.point_contains (71749/60000:ℚ))
  have h0 : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight4Corner3.range
    (RatInterval.point (71749/60000:ℚ)) (RatInterval.point (71749/60000:ℚ))
    (RatInterval.point (71749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight4 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (464552017/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight4Corner0Sound p hp) (minor300Cell14Weight4Corner1Sound p hp) (minor300Cell14Weight4Corner2Sound p hp) (minor300Cell14Weight4Corner3Sound p hp)

private def minor300Cell14Weight5Corner0 : MinorBoxPowers := ⟨⟨(5398084057654,5402436321281),(5398084057654,5402436321281)⟩,⟨(9110065654356,9111175663497),(9110065654356,9111175663497)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(7820318672280,7827577517885),(7820318672280,7827577517885)⟩,⟨(47722685927442,47741761115880),(47743878008482,47762967089982)⟩⟩
private theorem minor300Cell14Weight5Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1541308113/10000000000 : ℝ)≤minorWeight p (49051/60000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (49051/60000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1541308113/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight5Corner0.range
    (RatInterval.point (49051/60000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight5Corner1 : MinorBoxPowers := ⟨⟨(5398084057654,5402436321281),(5398084057654,5402436321281)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(8334007183639,8339740457773),(8334007183639,8339740457773)⟩,⟨(53617258211569,53640286953506),(53640071923739,53663116301662)⟩⟩
private theorem minor300Cell14Weight5Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1541308113/10000000000 : ℝ)≤minorWeight p (49051/60000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (49051/60000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1541308113/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight5Corner1.range
    (RatInterval.point (49051/60000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight5Corner2 : MinorBoxPowers := ⟨⟨(7248577081150,7251626672108),(7248577081150,7251626672108)⟩,⟨(9110065654356,9111175663497),(9110065654356,9111175663497)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(8661016465013,8665716030601),(8661016465013,8665716030601)⟩,⟨(53667178610851,53690241570293),(53685111428235,53708186682473)⟩⟩
private theorem minor300Cell14Weight5Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1541308113/10000000000 : ℝ)≤minorWeight p (54011/60000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (54011/60000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1541308113/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight5Corner2.range
    (RatInterval.point (54011/60000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight5Corner3 : MinorBoxPowers := ⟨⟨(7248577081150,7251626672108),(7248577081150,7251626672108)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(9229927380439,9232718859807),(9229927380439,9232718859807)⟩,⟨(59836964839600,59864345020323),(59856332671249,59883726669915)⟩⟩
private theorem minor300Cell14Weight5Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1541308113/10000000000 : ℝ)≤minorWeight p (54011/60000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (54011/60000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1541308113/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight5Corner3.range
    (RatInterval.point (54011/60000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight5 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1541308113/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight5Corner0Sound p hp) (minor300Cell14Weight5Corner1Sound p hp) (minor300Cell14Weight5Corner2Sound p hp) (minor300Cell14Weight5Corner3Sound p hp)

private def minor300Cell14Weight6Corner0 : MinorBoxPowers := ⟨⟨(9110065654356,9111175663497),(9110065654356,9111175663497)⟩,⟨(9110065654356,9111175663497),(9110065654356,9111175663497)⟩,⟨(7248577081150,7251626672108),(7248577081150,7251626672108)⟩,⟨(9374671892646,9376956531601),(9374671892646,9376956531601)⟩,⟨(47770322576586,47789428997940),(47786857317168,47805974582350)⟩⟩
private theorem minor300Cell14Weight6Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (888737291/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (54011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (54011/60000:ℚ))
  have h0 : (((888737291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (54011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight6Corner1 : MinorBoxPowers := ⟨⟨(9110065654356,9111175663497),(9110065654356,9111175663497)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(7248577081150,7251626672108),(7248577081150,7251626672108)⟩,⟨(9990460257651,9990496239570),(9990460257651,9990496239570)⟩,⟨(53667178610851,53690241570293),(53685111428235,53708186682473)⟩⟩
private theorem minor300Cell14Weight6Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (888737291/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (54011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (54011/60000:ℚ))
  have h0 : (((888737291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (54011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight6Corner2 : MinorBoxPowers := ⟨⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(9110065654356,9111175663497),(9110065654356,9111175663497)⟩,⟨(7248577081150,7251626672108),(7248577081150,7251626672108)⟩,⟨(9990460257651,9990496239570),(9990460257651,9990496239570)⟩,⟨(53667178610851,53690241570293),(53685111428235,53708186682473)⟩⟩
private theorem minor300Cell14Weight6Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (888737291/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (54011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (54011/60000:ℚ))
  have h0 : (((888737291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (54011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight6Corner3 : MinorBoxPowers := ⟨⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(10945372811319,10946667016272),(10945372811319,10946667016272)⟩,⟨(7248577081150,7251626672108),(7248577081150,7251626672108)⟩,⟨(10644180206708,10646697538079),(10644180206708,10646697538079)⟩,⟨(59836964839600,59864345020323),(59856332671249,59883726669915)⟩⟩
private theorem minor300Cell14Weight6Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (888737291/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (54011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (54011/60000:ℚ))
  have h0 : (((888737291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (54011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight6 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (888737291/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight6Corner0Sound p hp) (minor300Cell14Weight6Corner1Sound p hp) (minor300Cell14Weight6Corner2Sound p hp) (minor300Cell14Weight6Corner3Sound p hp)

private theorem minor300Cell14Weight7First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (12749/60000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (12749/60000 : ℝ)
  have h2 : (⟨(12749/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12749/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(36259757/125000000000:ℚ), (43981983301/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4189/60000:ℚ) (2900780560,2931831727)) (right:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(75774326800317/10000000000000:ℚ), (3798772609473/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) (right:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75777227580877/10000000000000:ℚ), (38031708078031/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40010376162703/5000000000000:ℚ), (40313610562713/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(87420664729/10000000000000:ℚ), (43981983301/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) (right:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(17728910807/500000000000:ℚ), (71426740881/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(79663618621001/10000000000000:ℚ), (40136321454643/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (79663618621001/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight7Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((12749/60000 : ℝ)^p+(97/50 : ℝ)^p) (12749/60000 : ℝ) := by
  let v0 : ℝ := (12749/60000 : ℝ)
  have h0 : (⟨(12749/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12749/60000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(87420664729/10000000000000:ℚ), (43981983301/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) (right:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(75774326800317/10000000000000:ℚ), (3798772609473/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) (right:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37930873732523/5000000000000:ℚ), (38031708078031/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5006875332693/625000000000:ℚ), (40313610562713/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(17728910807/500000000000:ℚ), (71426740881/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(79752871618683/10000000000000:ℚ), (40136321454643/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (79752871618683/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight7Data : MinorBoxPowers := ⟨⟨(87420664729,87963966602),(87420664729,87963966602)⟩,⟨(87420664729,87963966602),(87420664729,87963966602)⟩,⟨(75774326800317,75975452189460),(75774326800317,75975452189460)⟩,⟨(374911468775,379585948191),(374911468775,379585948191)⟩,⟨(297109666511928,297367445036758),(298434089898728,298693357237542)⟩⟩

theorem minor300Cell14Weight7 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(2555191/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight7First p hp y hy)
  have boundY : minorWeight p (12749/60000 : ℝ) y (97/50 : ℝ)≤minorWeight p (12749/60000 : ℝ) (12749/60000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (12749/60000 : ℝ) y,minorWeight_swap p (12749/60000 : ℝ) (12749/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(12749/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (12749/60000:ℚ)) (RatInterval.point_contains (12749/60000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor300Cell14Weight7Data.range (RatInterval.point (12749/60000:ℚ)) (RatInterval.point (12749/60000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((2555191/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight8First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4189/60000 : ℝ)^p) (12749/60000 : ℝ) := by
  let v0 : ℝ := (4189/60000 : ℝ)
  have h0 : (⟨(4189/60000:ℚ), (4189/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4189/60000:ℚ)
  let v2 : ℝ := (12749/60000 : ℝ)
  have h2 : (⟨(12749/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12749/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(75774326800317/10000000000000:ℚ), (22823051119583/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) (right:=powerIntervalFromScaled (103/50:ℚ) (91028675879803,91292204478332)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(36259757/125000000000:ℚ), (2931831727/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4189/60000:ℚ) (2900780560,2931831727)) (right:=powerIntervalFromScaled (4189/60000:ℚ) (2900780560,2931831727)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75777227580877/10000000000000:ℚ), (91295136310059/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40010376162703/5000000000000:ℚ), (96772844488663/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(87420664729/10000000000000:ℚ), (43981983301/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) (right:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(17728910807/500000000000:ℚ), (71426740881/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(79663618621001/10000000000000:ℚ), (96418266272523/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (79663618621001/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight8Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((12749/60000 : ℝ)^p+(4189/60000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (12749/60000 : ℝ)
  have h0 : (⟨(12749/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12749/60000:ℚ)
  let v2 : ℝ := (4189/60000 : ℝ)
  have h2 : (⟨(4189/60000:ℚ), (4189/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4189/60000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(87420664729/10000000000000:ℚ), (43981983301/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) (right:=powerIntervalFromScaled (12749/60000:ℚ) (87420664729,87963966602)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(36259757/125000000000:ℚ), (2931831727/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4189/60000:ℚ) (2900780560,2931831727)) (right:=powerIntervalFromScaled (4189/60000:ℚ) (2900780560,2931831727)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(90321445289/10000000000000:ℚ), (90895798329/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(3815177849/400000000000:ℚ), (96349546229/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(75774326800317/10000000000000:ℚ), (3798772609473/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) (right:=powerIntervalFromScaled (97/50:ℚ) (75774326800317,75975452189460)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(61468133900417/2000000000000:ℚ), (38557541986151/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-308364956442983/10000000000000:ℚ), (-19202769997241/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-19202769997241/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight8Data : MinorBoxPowers := ⟨⟨(87420664729,87963966602),(87420664729,87963966602)⟩,⟨(75774326800317,75975452189460),(75774326800317,75975452189460)⟩,⟨(2900780560,2931831727),(2900780560,2931831727)⟩,⟨(3908716721409,3922596986059),(3908716721409,3922596986059)⟩,⟨(296556790787519,296813948259128),(297876868159567,298135508929205)⟩⟩

theorem minor300Cell14Weight8 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4189/60000 : ℝ)^p) : minorWeight p x y z≤(103337/7812500 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4189/60000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight8First p hp y hy)
  have boundY : minorWeight p (12749/60000 : ℝ) y (4189/60000 : ℝ)≤minorWeight p (12749/60000 : ℝ) (97/50 : ℝ) (4189/60000 : ℝ) := by
    rw [minorWeight_swap p (12749/60000 : ℝ) y,minorWeight_swap p (12749/60000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(12749/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (12749/60000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (4189/60000:ℚ))
  have exactUpper : ((minor300Cell14Weight8Data.range (RatInterval.point (12749/60000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (4189/60000:ℚ))).hi:ℝ)≤
      (((103337/7812500:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight9Corner0 : MinorBoxPowers := ⟨⟨(11267301145819,11269060983995),(11267301145819,11269060983995)⟩,⟨(11267301145819,11269060983995),(11267301145819,11269060983995)⟩,⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(10859571952371,10862964527312),(10859571952371,10862964527312)⟩,⟨(110076545465184,110144080928790),(110166051791777,110233665081379)⟩⟩
private theorem minor300Cell14Weight9Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (828044027/10000000000 : ℝ)≤minorWeight p (62389/60000 : ℝ) (62389/60000 : ℝ) (74549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62389/60000:ℚ))
    (RatInterval.point_contains (62389/60000:ℚ)) (RatInterval.point_contains (74549/60000:ℚ))
  have h0 : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight9Corner0.range
    (RatInterval.point (62389/60000:ℚ)) (RatInterval.point (62389/60000:ℚ))
    (RatInterval.point (74549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight9Corner1 : MinorBoxPowers := ⟨⟨(11267301145819,11269060983995),(11267301145819,11269060983995)⟩,⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(13106212265678,13119648112699),(13106212265678,13119648112699)⟩,⟨(148132633763811,148234772664859),(148308249500212,148410554454327)⟩⟩
private theorem minor300Cell14Weight9Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (828044027/10000000000 : ℝ)≤minorWeight p (62389/60000 : ℝ) (74549/60000 : ℝ) (74549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62389/60000:ℚ))
    (RatInterval.point_contains (74549/60000:ℚ)) (RatInterval.point_contains (74549/60000:ℚ))
  have h0 : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight9Corner1.range
    (RatInterval.point (62389/60000:ℚ)) (RatInterval.point (74549/60000:ℚ))
    (RatInterval.point (74549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight9Corner2 : MinorBoxPowers := ⟨⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(11267301145819,11269060983995),(11267301145819,11269060983995)⟩,⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(13106212265678,13119648112699),(13106212265678,13119648112699)⟩,⟨(148132633763811,148234772664859),(148308249500212,148410554454327)⟩⟩
private theorem minor300Cell14Weight9Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (828044027/10000000000 : ℝ)≤minorWeight p (74549/60000 : ℝ) (62389/60000 : ℝ) (74549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (74549/60000:ℚ))
    (RatInterval.point_contains (62389/60000:ℚ)) (RatInterval.point_contains (74549/60000:ℚ))
  have h0 : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight9Corner2.range
    (RatInterval.point (74549/60000:ℚ)) (RatInterval.point (62389/60000:ℚ))
    (RatInterval.point (74549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight9Corner3 : MinorBoxPowers := ⟨⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(19415652368595,19432521181906),(19415652368595,19432521181906)⟩,⟨(15817640023602,15845137500750),(15817640023602,15845137500750)⟩,⟨(190603050740311,190746768672835),(190880144524920,191024142351467)⟩⟩
private theorem minor300Cell14Weight9Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (828044027/10000000000 : ℝ)≤minorWeight p (74549/60000 : ℝ) (74549/60000 : ℝ) (74549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (74549/60000:ℚ))
    (RatInterval.point_contains (74549/60000:ℚ)) (RatInterval.point_contains (74549/60000:ℚ))
  have h0 : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight9Corner3.range
    (RatInterval.point (74549/60000:ℚ)) (RatInterval.point (74549/60000:ℚ))
    (RatInterval.point (74549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight9 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (828044027/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight9Corner0Sound p hp) (minor300Cell14Weight9Corner1Sound p hp) (minor300Cell14Weight9Corner2Sound p hp) (minor300Cell14Weight9Corner3Sound p hp)

private def minor300Cell14Weight10Corner0 : MinorBoxPowers := ⟨⟨(5068350147592,5072854497518),(5068350147592,5072854497518)⟩,⟨(8685809840065,8687409702968),(8685809840065,8687409702968)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(7526062569326,7534138618124),(7526062569326,7534138618124)⟩,⟨(46911499477264,46930044689913),(46936789351162,46955351032663)⟩⟩
private theorem minor300Cell14Weight10Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1474670101/10000000000 : ℝ)≤minorWeight p (16017/20000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (16017/20000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1474670101/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight10Corner0.range
    (RatInterval.point (16017/20000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight10Corner1 : MinorBoxPowers := ⟨⟨(5068350147592,5072854497518),(5068350147592,5072854497518)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(8279946270001,8285845836350),(8279946270001,8285845836350)⟩,⟨(55801297731916,55825834475632),(55829800095770,55854356665848)⟩⟩
private theorem minor300Cell14Weight10Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1474670101/10000000000 : ℝ)≤minorWeight p (16017/20000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (16017/20000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1474670101/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight10Corner1.range
    (RatInterval.point (16017/20000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight10Corner2 : MinorBoxPowers := ⟨⟨(7667128911238,7669791750231),(7667128911238,7669791750231)⟩,⟨(8685809840065,8687409702968),(8685809840065,8687409702968)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(8686398724899,8691016089343),(8686398724899,8691016089343)⟩,⟨(55283795659317,55307973076209),(55304683471830,55328875368215)⟩⟩
private theorem minor300Cell14Weight10Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1474670101/10000000000 : ℝ)≤minorWeight p (18337/20000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (18337/20000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1474670101/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight10Corner2.range
    (RatInterval.point (18337/20000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight10Corner3 : MinorBoxPowers := ⟨⟨(7667128911238,7669791750231),(7667128911238,7669791750231)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(9556512991946,9558148997192),(9556512991946,9558148997192)⟩,⟨(64749731678147,64780666910170),(64773460121783,64804412762066)⟩⟩
private theorem minor300Cell14Weight10Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1474670101/10000000000 : ℝ)≤minorWeight p (18337/20000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (18337/20000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1474670101/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight10Corner3.range
    (RatInterval.point (18337/20000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight10 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1474670101/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight10Corner0Sound p hp) (minor300Cell14Weight10Corner1Sound p hp) (minor300Cell14Weight10Corner2Sound p hp) (minor300Cell14Weight10Corner3Sound p hp)

private def minor300Cell14Weight11Corner0 : MinorBoxPowers := ⟨⟨(8685809840065,8687409702968),(8685809840065,8687409702968)⟩,⟨(8685809840065,8687409702968),(8685809840065,8687409702968)⟩,⟨(7667128911238,7669791750231),(7667128911238,7669791750231)⟩,⟨(9069997090742,9073338653248),(9069997090742,9073338653248)⟩,⟨(46428983177087,46447214843883),(46447169123527,46465412584621)⟩⟩
private theorem minor300Cell14Weight11Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1693436927/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (18337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (18337/20000:ℚ))
  have h0 : (((1693436927/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (18337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight11Corner1 : MinorBoxPowers := ⟨⟨(8685809840065,8687409702968),(8685809840065,8687409702968)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(7667128911238,7669791750231),(7667128911238,7669791750231)⟩,⟨(9978536304825,9978617213248),(9978536304825,9978617213248)⟩,⟨(55283795659317,55307973076209),(55304683471830,55328875368215)⟩⟩
private theorem minor300Cell14Weight11Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1693436927/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (18337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (18337/20000:ℚ))
  have h0 : (((1693436927/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (18337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight11Corner2 : MinorBoxPowers := ⟨⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(8685809840065,8687409702968),(8685809840065,8687409702968)⟩,⟨(7667128911238,7669791750231),(7667128911238,7669791750231)⟩,⟨(9978536304825,9978617213248),(9978536304825,9978617213248)⟩,⟨(55283795659317,55307973076209),(55304683471830,55328875368215)⟩⟩
private theorem minor300Cell14Weight11Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1693436927/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (18337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (18337/20000:ℚ))
  have h0 : (((1693436927/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (18337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight11Corner3 : MinorBoxPowers := ⟨⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(11439825070878,11441839430085),(11439825070878,11441839430085)⟩,⟨(7667128911238,7669791750231),(7667128911238,7669791750231)⟩,⟨(10974218564282,10978083652130),(10974218564282,10978083652130)⟩,⟨(64749731678147,64780666910170),(64773460121783,64804412762066)⟩⟩
private theorem minor300Cell14Weight11Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1693436927/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (18337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (18337/20000:ℚ))
  have h0 : (((1693436927/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (18337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight11 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1693436927/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight11Corner0Sound p hp) (minor300Cell14Weight11Corner1Sound p hp) (minor300Cell14Weight11Corner2Sound p hp) (minor300Cell14Weight11Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell14Weight12First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (4883/20000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (4883/20000 : ℝ)
  have h2 : (⟨(4883/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4883/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(456429071/10000000000000:ℚ), (8405411503/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (763/20000:ℚ) (456429071,462431407)) (right:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(72250019777167/10000000000000:ℚ), (72437274907571/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) (right:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36125238103119/5000000000000:ℚ), (72571761491619/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76296502873787/10000000000000:ℚ), (76926067181117/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(66865114697/5000000000000:ℚ), (8405411503/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) (right:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(271204905211/5000000000000:ℚ), (109203106247/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9468810917819/1250000000000:ℚ), (15276731474139/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9468810917819/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight12Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4883/20000 : ℝ)^p+(191/100 : ℝ)^p) (4883/20000 : ℝ) := by
  let v0 : ℝ := (4883/20000 : ℝ)
  have h0 : (⟨(4883/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4883/20000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(66865114697/5000000000000:ℚ), (8405411503/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) (right:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(72250019777167/10000000000000:ℚ), (72437274907571/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) (right:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(72383750006561/10000000000000:ℚ), (72571761491619/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4777327500433/625000000000:ℚ), (76926067181117/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(271204905211/5000000000000:ℚ), (109203106247/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(75891224475693/10000000000000:ℚ), (15276731474139/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (75891224475693/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight12Data : MinorBoxPowers := ⟨⟨(133730229394,134486584048),(133730229394,134486584048)⟩,⟨(133730229394,134486584048),(133730229394,134486584048)⟩,⟨(72250019777167,72437274907571),(72250019777167,72437274907571)⟩,⟨(503306181883,509015504259),(503306181883,509015504259)⟩,⟨(274996352626922,275229501774789),(276194829727513,276429302365805)⟩⟩

theorem minor300Cell14Weight12 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(18509901/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight12First p hp y hy)
  have boundY : minorWeight p (4883/20000 : ℝ) y (191/100 : ℝ)≤minorWeight p (4883/20000 : ℝ) (4883/20000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (4883/20000 : ℝ) y,minorWeight_swap p (4883/20000 : ℝ) (4883/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4883/20000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (4883/20000:ℚ)) (RatInterval.point_contains (4883/20000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor300Cell14Weight12Data.range (RatInterval.point (4883/20000:ℚ)) (RatInterval.point (4883/20000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((18509901/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight13First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(763/20000 : ℝ)^p) (4883/20000 : ℝ) := by
  let v0 : ℝ := (763/20000 : ℝ)
  have h0 : (⟨(763/20000:ℚ), (763/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (763/20000:ℚ)
  let v2 : ℝ := (4883/20000 : ℝ)
  have h2 : (⟨(4883/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4883/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(72250019777167/10000000000000:ℚ), (95421806775231/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) (right:=powerIntervalFromScaled (209/100:ℚ) (95140855085510,95421806775231)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(456429071/10000000000000:ℚ), (462431407/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (763/20000:ℚ) (456429071,462431407)) (right:=powerIntervalFromScaled (763/20000:ℚ) (456429071,462431407)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36125238103119/5000000000000:ℚ), (47711134603319/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76296502873787/10000000000000:ℚ), (101147605359037/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(66865114697/5000000000000:ℚ), (8405411503/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) (right:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(271204905211/5000000000000:ℚ), (109203106247/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9468810917819/1250000000000:ℚ), (20121039109723/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9468810917819/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight13Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4883/20000 : ℝ)^p+(763/20000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (4883/20000 : ℝ)
  have h0 : (⟨(4883/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4883/20000:ℚ)
  let v2 : ℝ := (763/20000 : ℝ)
  have h2 : (⟨(763/20000:ℚ), (763/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (763/20000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66865114697/5000000000000:ℚ), (8405411503/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) (right:=powerIntervalFromScaled (4883/20000:ℚ) (133730229394,134486584048)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(456429071/10000000000000:ℚ), (462431407/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (763/20000:ℚ) (456429071,462431407)) (right:=powerIntervalFromScaled (763/20000:ℚ) (456429071,462431407)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(26837331693/2000000000000:ℚ), (26989803091/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(141701111339/10000000000000:ℚ), (143045956383/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(72250019777167/10000000000000:ℚ), (72437274907571/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) (right:=powerIntervalFromScaled (191/100:ℚ) (72250019777167,72437274907571)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(293046080216189/10000000000000:ℚ), (294095336124739/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-1469768175067/50000000000:ℚ), (-146451517129903/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-146451517129903/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight13Data : MinorBoxPowers := ⟨⟨(133730229394,134486584048),(133730229394,134486584048)⟩,⟨(72250019777167,72437274907571),(72250019777167,72437274907571)⟩,⟨(456429071,462431407),(456429071,462431407)⟩,⟨(4454628606008,4468242563457),(4454628606008,4468242563457)⟩,⟨(274151467082081,274383684017475),(275343701608424,275577234199950)⟩⟩

theorem minor300Cell14Weight13 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(763/20000 : ℝ)^p) : minorWeight p x y z≤(162984449/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(763/20000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight13First p hp y hy)
  have boundY : minorWeight p (4883/20000 : ℝ) y (763/20000 : ℝ)≤minorWeight p (4883/20000 : ℝ) (191/100 : ℝ) (763/20000 : ℝ) := by
    rw [minorWeight_swap p (4883/20000 : ℝ) y,minorWeight_swap p (4883/20000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(4883/20000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (4883/20000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (763/20000:ℚ))
  have exactUpper : ((minor300Cell14Weight13Data.range (RatInterval.point (4883/20000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (763/20000:ℚ))).hi:ℝ)≤
      (((162984449/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight14Corner0 : MinorBoxPowers := ⟨⟨(9791865324283,9792134548232),(9791865324283,9792134548232)⟩,⟨(9791865324283,9792134548232),(9791865324283,9792134548232)⟩,⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(9855336911052,9855878856657),(9855336911052,9855878856657)⟩,⟨(107302924578806,107368057679271),(107401246978722,107466464929897)⟩⟩
private theorem minor300Cell14Weight14Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (741116841/10000000000 : ℝ)≤minorWeight p (19863/20000 : ℝ) (19863/20000 : ℝ) (25783/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (19863/20000:ℚ))
    (RatInterval.point_contains (19863/20000:ℚ)) (RatInterval.point_contains (25783/20000:ℚ))
  have h0 : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight14Corner0.range
    (RatInterval.point (19863/20000:ℚ)) (RatInterval.point (19863/20000:ℚ))
    (RatInterval.point (25783/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight14Corner1 : MinorBoxPowers := ⟨⟨(9791865324283,9792134548232),(9791865324283,9792134548232)⟩,⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(12981597056474,12994434904882),(12981597056474,12994434904882)⟩,⟨(164071200778554,164188619937594),(164300327506637,164417969315319)⟩⟩
private theorem minor300Cell14Weight14Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (741116841/10000000000 : ℝ)≤minorWeight p (19863/20000 : ℝ) (25783/20000 : ℝ) (25783/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (19863/20000:ℚ))
    (RatInterval.point_contains (25783/20000:ℚ)) (RatInterval.point_contains (25783/20000:ℚ))
  have h0 : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight14Corner1.range
    (RatInterval.point (19863/20000:ℚ)) (RatInterval.point (25783/20000:ℚ))
    (RatInterval.point (25783/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight14Corner2 : MinorBoxPowers := ⟨⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(9791865324283,9792134548232),(9791865324283,9792134548232)⟩,⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(12981597056474,12994434904882),(12981597056474,12994434904882)⟩,⟨(164071200778554,164188619937594),(164300327506637,164417969315319)⟩⟩
private theorem minor300Cell14Weight14Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (741116841/10000000000 : ℝ)≤minorWeight p (25783/20000 : ℝ) (19863/20000 : ℝ) (25783/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (25783/20000:ℚ))
    (RatInterval.point_contains (19863/20000:ℚ)) (RatInterval.point_contains (25783/20000:ℚ))
  have h0 : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight14Corner2.range
    (RatInterval.point (25783/20000:ℚ)) (RatInterval.point (19863/20000:ℚ))
    (RatInterval.point (25783/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight14Corner3 : MinorBoxPowers := ⟨⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(21731382310196,21753471142888),(21731382310196,21753471142888)⟩,⟨(17098613384729,17133390773055),(17098613384729,17133390773055)⟩,⟨(230137661556585,230322289927244),(230529096017320,230714138676183)⟩⟩
private theorem minor300Cell14Weight14Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (741116841/10000000000 : ℝ)≤minorWeight p (25783/20000 : ℝ) (25783/20000 : ℝ) (25783/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (25783/20000:ℚ))
    (RatInterval.point_contains (25783/20000:ℚ)) (RatInterval.point_contains (25783/20000:ℚ))
  have h0 : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight14Corner3.range
    (RatInterval.point (25783/20000:ℚ)) (RatInterval.point (25783/20000:ℚ))
    (RatInterval.point (25783/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight14 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (741116841/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight14Corner0Sound p hp) (minor300Cell14Weight14Corner1Sound p hp) (minor300Cell14Weight14Corner2Sound p hp) (minor300Cell14Weight14Corner3Sound p hp)

private def minor300Cell14Weight15Corner0 : MinorBoxPowers := ⟨⟨(4752453538708,4757077308889),(4752453538708,4757077308889)⟩,⟨(8275061536053,8277109880623),(8275061536053,8277109880623)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(7237660190636,7246495172238),(7237660190636,7246495172238)⟩,⟨(46236378075735,46254484942608),(46265668030873,46283793863178)⟩⟩
private theorem minor300Cell14Weight15Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1411764321/10000000000 : ℝ)≤minorWeight p (47051/60000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47051/60000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1411764321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight15Corner0.range
    (RatInterval.point (47051/60000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight15Corner1 : MinorBoxPowers := ⟨⟨(4752453538708,4757077308889),(4752453538708,4757077308889)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(8220663689534,8226744083226),(8220663689534,8226744083226)⟩,⟨(58167781559075,58193976946927),(58202407678550,58228627520862)⟩⟩
private theorem minor300Cell14Weight15Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1411764321/10000000000 : ℝ)≤minorWeight p (47051/60000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47051/60000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1411764321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight15Corner1.range
    (RatInterval.point (47051/60000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight15Corner2 : MinorBoxPowers := ⟨⟨(8101651409760,8103881176369),(8101651409760,8103881176369)⟩,⟨(8275061536053,8277109880623),(8275061536053,8277109880623)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(8706526485022,8711078466799),(8706526485022,8711078466799)⟩,⟨(57068833253337,57094255273422),(57092640504557,57118079221612)⟩⟩
private theorem minor300Cell14Weight15Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1411764321/10000000000 : ℝ)≤minorWeight p (56011/60000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (56011/60000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1411764321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight15Corner2.range
    (RatInterval.point (56011/60000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight15Corner3 : MinorBoxPowers := ⟨⟨(8101651409760,8103881176369),(8101651409760,8103881176369)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(9889028256672,9889444694562),(9889028256672,9889444694562)⟩,⟨(69983913820195,70018741574673),(70012453299291,70047302559497)⟩⟩
private theorem minor300Cell14Weight15Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1411764321/10000000000 : ℝ)≤minorWeight p (56011/60000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (56011/60000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1411764321/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight15Corner3.range
    (RatInterval.point (56011/60000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight15 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1411764321/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight15Corner0Sound p hp) (minor300Cell14Weight15Corner1Sound p hp) (minor300Cell14Weight15Corner2Sound p hp) (minor300Cell14Weight15Corner3Sound p hp)

private def minor300Cell14Weight16Corner0 : MinorBoxPowers := ⟨⟨(8275061536053,8277109880623),(8275061536053,8277109880623)⟩,⟨(8275061536053,8277109880623),(8275061536053,8277109880623)⟩,⟨(8101651409760,8103881176369),(8101651409760,8103881176369)⟩,⟨(8770635240485,8774977807963),(8770635240485,8774977807963)⟩,⟨(45234917042607,45252378333640),(45254337572304,45271811328932)⟩⟩
private theorem minor300Cell14Weight16Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1614561423/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (56011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (56011/60000:ℚ))
  have h0 : (((1614561423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (56011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight16Corner1 : MinorBoxPowers := ⟨⟨(8275061536053,8277109880623),(8275061536053,8277109880623)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(8101651409760,8103881176369),(8101651409760,8103881176369)⟩,⟨(9961844125935,9961987836363),(9961844125935,9961987836363)⟩,⟨(57068833253337,57094255273422),(57092640504557,57118079221612)⟩⟩
private theorem minor300Cell14Weight16Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1614561423/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (56011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (56011/60000:ℚ))
  have h0 : (((1614561423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (56011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight16Corner2 : MinorBoxPowers := ⟨⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(8275061536053,8277109880623),(8275061536053,8277109880623)⟩,⟨(8101651409760,8103881176369),(8101651409760,8103881176369)⟩,⟨(9961844125935,9961987836363),(9961844125935,9961987836363)⟩,⟨(57068833253337,57094255273422),(57092640504557,57118079221612)⟩⟩
private theorem minor300Cell14Weight16Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1614561423/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (56011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (56011/60000:ℚ))
  have h0 : (((1614561423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (56011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight16Corner3 : MinorBoxPowers := ⟨⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(11949087029104,11951872394712),(11949087029104,11951872394712)⟩,⟨(8101651409760,8103881176369),(8101651409760,8103881176369)⟩,⟨(11309567251755,11314840449798),(11309567251755,11314840449798)⟩,⟨(69983913820195,70018741574673),(70012453299291,70047302559497)⟩⟩
private theorem minor300Cell14Weight16Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1614561423/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (56011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (56011/60000:ℚ))
  have h0 : (((1614561423/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (56011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight16 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1614561423/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight16Corner0Sound p hp) (minor300Cell14Weight16Corner1Sound p hp) (minor300Cell14Weight16Corner2Sound p hp) (minor300Cell14Weight16Corner3Sound p hp)

private theorem minor300Cell14Weight17First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (16549/60000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (16549/60000 : ℝ)
  have h2 : (⟨(16549/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16549/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10071/50000000000:ℚ), (195225374697/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (389/60000:ℚ) (2014200,2055209)) (right:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(68837705716643/10000000000000:ℚ), (17252936640381/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) (right:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68837707730843/10000000000000:ℚ), (69206971936221/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7269261936377/1000000000000:ℚ), (14671878050479/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12138884087/625000000000:ℚ), (195225374697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) (right:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(787765021709/10000000000000:ℚ), (79261502127/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28760001737/4000000000:ℚ), (36285812615343/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28760001737/4000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight17Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((16549/60000 : ℝ)^p+(47/25 : ℝ)^p) (16549/60000 : ℝ) := by
  let v0 : ℝ := (16549/60000 : ℝ)
  have h0 : (⟨(16549/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16549/60000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(12138884087/625000000000:ℚ), (195225374697/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) (right:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(68837705716643/10000000000000:ℚ), (17252936640381/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) (right:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13806385572407/2000000000000:ℚ), (69206971936221/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18224428955577/2500000000000:ℚ), (14671878050479/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(787765021709/10000000000000:ℚ), (79261502127/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(36052550400519/5000000000000:ℚ), (36285812615343/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (36052550400519/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight17Data : MinorBoxPowers := ⟨⟨(194222145392,195225374697),(194222145392,195225374697)⟩,⟨(194222145392,195225374697),(194222145392,195225374697)⟩,⟨(68837705716643,69011746561524),(68837705716643,69011746561524)⟩,⟨(651801674462,658552659245),(651801674462,658552659245)⟩,⟨(254438507201779,254649167365123),(255521812311506,255733647218769)⟩⟩

theorem minor300Cell14Weight17 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(25882587/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight17First p hp y hy)
  have boundY : minorWeight p (16549/60000 : ℝ) y (47/25 : ℝ)≤minorWeight p (16549/60000 : ℝ) (16549/60000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (16549/60000 : ℝ) y,minorWeight_swap p (16549/60000 : ℝ) (16549/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(16549/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (16549/60000:ℚ)) (RatInterval.point_contains (16549/60000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor300Cell14Weight17Data.range (RatInterval.point (16549/60000:ℚ)) (RatInterval.point (16549/60000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((25882587/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight18First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(389/60000 : ℝ)^p) (16549/60000 : ℝ) := by
  let v0 : ℝ := (389/60000 : ℝ)
  have h0 : (⟨(389/60000:ℚ), (389/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (389/60000:ℚ)
  let v2 : ℝ := (16549/60000 : ℝ)
  have h2 : (⟨(16549/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16549/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(68837705716643/10000000000000:ℚ), (99675341995423/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) (right:=powerIntervalFromScaled (53/25:ℚ) (99376201156620,99675341995423)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10071/50000000000:ℚ), (2055209/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (389/60000:ℚ) (2014200,2055209)) (right:=powerIntervalFromScaled (389/60000:ℚ) (2014200,2055209)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68837707730843/10000000000000:ℚ), (12459418006329/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7269261936377/1000000000000:ℚ), (10565586469367/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12138884087/625000000000:ℚ), (195225374697/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) (right:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(787765021709/10000000000000:ℚ), (79261502127/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28760001737/4000000000:ℚ), (104868099671961/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28760001737/4000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight18Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((16549/60000 : ℝ)^p+(389/60000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (16549/60000 : ℝ)
  have h0 : (⟨(16549/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16549/60000:ℚ)
  let v2 : ℝ := (389/60000 : ℝ)
  have h2 : (⟨(389/60000:ℚ), (389/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (389/60000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12138884087/625000000000:ℚ), (195225374697/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) (right:=powerIntervalFromScaled (16549/60000:ℚ) (194222145392,195225374697)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(10071/50000000000:ℚ), (2055209/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (389/60000:ℚ) (2014200,2055209)) (right:=powerIntervalFromScaled (389/60000:ℚ) (2014200,2055209)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(24278019949/1250000000000:ℚ), (97613714953/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(205100712529/10000000000000:ℚ), (206941075701/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(68837705716643/10000000000000:ℚ), (17252936640381/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) (right:=powerIntervalFromScaled (47/25:ℚ) (68837705716643,69011746561524)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(17450358399169/625000000000:ℚ), (70046922759947/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-279982590327259/10000000000000:ℚ), (-278998793311003/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-278998793311003/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight18Data : MinorBoxPowers := ⟨⟨(194222145392,195225374697),(194222145392,195225374697)⟩,⟨(68837705716643,69011746561524),(68837705716643,69011746561524)⟩,⟨(2014200,2055209),(2014200,2055209)⟩,⟨(4984998777359,4998111527471),(4984998777359,4998111527471)⟩,⟨(253245524333492,253454892183812),(254320619617814,254531152014151)⟩⟩

theorem minor300Cell14Weight18 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(389/60000 : ℝ)^p) : minorWeight p x y z≤(39472457/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(389/60000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight18First p hp y hy)
  have boundY : minorWeight p (16549/60000 : ℝ) y (389/60000 : ℝ)≤minorWeight p (16549/60000 : ℝ) (47/25 : ℝ) (389/60000 : ℝ) := by
    rw [minorWeight_swap p (16549/60000 : ℝ) y,minorWeight_swap p (16549/60000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(16549/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (16549/60000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (389/60000:ℚ))
  have exactUpper : ((minor300Cell14Weight18Data.range (RatInterval.point (16549/60000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (389/60000:ℚ))).hi:ℝ)≤
      (((39472457/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight19Corner0 : MinorBoxPowers := ⟨⟨(8450953086373,8452812565407),(8450953086373,8452812565407)⟩,⟨(8450953086373,8452812565407),(8450953086373,8452812565407)⟩,⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(8899374812496,8903291535559),(8899374812496,8903291535559)⟩,⟨(106491009783407,106555443097261),(106628749580447,106693301500509)⟩⟩
private theorem minor300Cell14Weight19Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (41621041/625000000 : ℝ)≤minorWeight p (56789/60000 : ℝ) (56789/60000 : ℝ) (80149/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (56789/60000:ℚ))
    (RatInterval.point_contains (56789/60000:ℚ)) (RatInterval.point_contains (80149/60000:ℚ))
  have h0 : (((41621041/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight19Corner0.range
    (RatInterval.point (56789/60000:ℚ)) (RatInterval.point (56789/60000:ℚ))
    (RatInterval.point (80149/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight19Corner1 : MinorBoxPowers := ⟨⟨(8450953086373,8452812565407),(8450953086373,8452812565407)⟩,⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(12810438003124,12822461930260),(12810438003124,12822461930260)⟩,⟨(183303813519425,183440196048593),(183616499815005,183753195075170)⟩⟩
private theorem minor300Cell14Weight19Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (41621041/625000000 : ℝ)≤minorWeight p (56789/60000 : ℝ) (80149/60000 : ℝ) (80149/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (56789/60000:ℚ))
    (RatInterval.point_contains (80149/60000:ℚ)) (RatInterval.point_contains (80149/60000:ℚ))
  have h0 : (((41621041/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight19Corner1.range
    (RatInterval.point (56789/60000:ℚ)) (RatInterval.point (80149/60000:ℚ))
    (RatInterval.point (80149/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight19Corner2 : MinorBoxPowers := ⟨⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(8450953086373,8452812565407),(8450953086373,8452812565407)⟩,⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(12810438003124,12822461930260),(12810438003124,12822461930260)⟩,⟨(183303813519425,183440196048593),(183616499815005,183753195075170)⟩⟩
private theorem minor300Cell14Weight19Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (41621041/625000000 : ℝ)≤minorWeight p (80149/60000 : ℝ) (56789/60000 : ℝ) (80149/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (80149/60000:ℚ))
    (RatInterval.point_contains (56789/60000:ℚ)) (RatInterval.point_contains (80149/60000:ℚ))
  have h0 : (((41621041/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight19Corner2.range
    (RatInterval.point (80149/60000:ℚ)) (RatInterval.point (56789/60000:ℚ))
    (RatInterval.point (80149/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight19Corner3 : MinorBoxPowers := ⟨⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(24226038177675,24254112335481),(24226038177675,24254112335481)⟩,⟨(18432208040868,18474952838490),(18432208040868,18474952838490)⟩,⟨(276016078434087,276250353590899),(276551339258016,276786205850572)⟩⟩
private theorem minor300Cell14Weight19Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (41621041/625000000 : ℝ)≤minorWeight p (80149/60000 : ℝ) (80149/60000 : ℝ) (80149/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (80149/60000:ℚ))
    (RatInterval.point_contains (80149/60000:ℚ)) (RatInterval.point_contains (80149/60000:ℚ))
  have h0 : (((41621041/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight19Corner3.range
    (RatInterval.point (80149/60000:ℚ)) (RatInterval.point (80149/60000:ℚ))
    (RatInterval.point (80149/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight19 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (41621041/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight19Corner0Sound p hp) (minor300Cell14Weight19Corner1Sound p hp) (minor300Cell14Weight19Corner2Sound p hp) (minor300Cell14Weight19Corner3Sound p hp)

private def minor300Cell14Weight20Corner0 : MinorBoxPowers := ⟨⟨(4450089174763,4454801554952),(4450089174763,4454801554952)⟩,⟨(7877595959935,7880052941115),(7877595959935,7880052941115)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(6955099070346,6964635663579),(6955099070346,6964635663579)⟩,⟨(45694102862751,45711859463806),(45727325771324,45745103784530)⟩⟩
private theorem minor300Cell14Weight20Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (5366473/40000000 : ℝ)≤minorWeight p (46051/60000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (46051/60000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((5366473/40000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight20Corner0.range
    (RatInterval.point (46051/60000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight20Corner1 : MinorBoxPowers := ⟨⟨(4450089174763,4454801554952),(4450089174763,4454801554952)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(8156165994822,8162441296106),(8156165994822,8162441296106)⟩,⟨(60724219863604,60752234693038),(60765448748407,60793493149674)⟩⟩
private theorem minor300Cell14Weight20Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (5366473/40000000 : ℝ)≤minorWeight p (46051/60000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (46051/60000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((5366473/40000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight20Corner1.range
    (RatInterval.point (46051/60000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight20Corner2 : MinorBoxPowers := ⟨⟨(8552452479370,8554200790641),(8552452479370,8554200790641)⟩,⟨(7877595959935,7880052941115),(7877595959935,7880052941115)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(8721397672783,8725901234803),(8721397672783,8725901234803)⟩,⟨(59028886125304,59055691219827),(59055583821396,59082407870891)⟩⟩
private theorem minor300Cell14Weight20Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (5366473/40000000 : ℝ)≤minorWeight p (57011/60000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (57011/60000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((5366473/40000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight20Corner2.range
    (RatInterval.point (57011/60000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight20Corner3 : MinorBoxPowers := ⟨⟨(8552452479370,8554200790641),(8552452479370,8554200790641)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(10226616297697,10227484383274),(10226616297697,10227484383274)⟩,⟨(75555280363089,75594361394136),(75589110715775,75628217902772)⟩⟩
private theorem minor300Cell14Weight20Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (5366473/40000000 : ℝ)≤minorWeight p (57011/60000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (57011/60000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((5366473/40000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight20Corner3.range
    (RatInterval.point (57011/60000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight20 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (5366473/40000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight20Corner0Sound p hp) (minor300Cell14Weight20Corner1Sound p hp) (minor300Cell14Weight20Corner2Sound p hp) (minor300Cell14Weight20Corner3Sound p hp)

private def minor300Cell14Weight21Corner0 : MinorBoxPowers := ⟨⟨(7877595959935,7880052941115),(7877595959935,7880052941115)⟩,⟨(7877595959935,7880052941115),(7877595959935,7880052941115)⟩,⟨(8552452479370,8554200790641),(8552452479370,8554200790641)⟩,⟨(8476576257668,8481864682286),(8476576257668,8481864682286)⟩,⟨(44183588569580,44200378245163),(44203847574543,44220650132095)⟩⟩
private theorem minor300Cell14Weight21Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1540461361/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (57011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (57011/60000:ℚ))
  have h0 : (((1540461361/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (57011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight21Corner1 : MinorBoxPowers := ⟨⟨(7877595959935,7880052941115),(7877595959935,7880052941115)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(8552452479370,8554200790641),(8552452479370,8554200790641)⟩,⟨(9940385079500,9940609372106),(9940385079500,9940609372106)⟩,⟨(59028886125304,59055691219827),(59055583821396,59082407870891)⟩⟩
private theorem minor300Cell14Weight21Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1540461361/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (57011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (57011/60000:ℚ))
  have h0 : (((1540461361/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (57011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight21Corner2 : MinorBoxPowers := ⟨⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(7877595959935,7880052941115),(7877595959935,7880052941115)⟩,⟨(8552452479370,8554200790641),(8552452479370,8554200790641)⟩,⟨(9940385079500,9940609372106),(9940385079500,9940609372106)⟩,⟨(59028886125304,59055691219827),(59055583821396,59082407870891)⟩⟩
private theorem minor300Cell14Weight21Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1540461361/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (57011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (57011/60000:ℚ))
  have h0 : (((1540461361/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (57011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight21Corner3 : MinorBoxPowers := ⟨⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(12473383259240,12476992114525),(12473383259240,12476992114525)⟩,⟨(8552452479370,8554200790641),(8552452479370,8554200790641)⟩,⟨(11650234752642,11656977124387),(11650234752642,11656977124387)⟩,⟨(75555280363089,75594361394136),(75589110715775,75628217902772)⟩⟩
private theorem minor300Cell14Weight21Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1540461361/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (57011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (57011/60000:ℚ))
  have h0 : (((1540461361/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (57011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight21 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1540461361/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight21Corner0Sound p hp) (minor300Cell14Weight21Corner1Sound p hp) (minor300Cell14Weight21Corner2Sound p hp) (minor300Cell14Weight21Corner3Sound p hp)

private theorem minor300Cell14Weight22First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (18449/60000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (18449/60000 : ℝ)
  have h2 : (⟨(18449/60000:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18449/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (272133965343/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65535527885389/10000000000000:ℚ), (16424248131949/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) (right:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65535527885389/10000000000000:ℚ), (65969126493139/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6920551744697/1000000000000:ℚ), (8740909260341/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(13542662037/500000000000:ℚ), (272133965343/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) (right:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1098580744441/10000000000000:ℚ), (1104863899293/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(68100653547677/10000000000000:ℚ), (68828693338287/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (68100653547677/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight22Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18449/60000 : ℝ)^p+(37/20 : ℝ)^p) (18449/60000 : ℝ) := by
  let v0 : ℝ := (18449/60000 : ℝ)
  have h0 : (⟨(18449/60000:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18449/60000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(13542662037/500000000000:ℚ), (272133965343/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) (right:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(65535527885389/10000000000000:ℚ), (16424248131949/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) (right:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65806381126129/10000000000000:ℚ), (65969126493139/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8686442308649/1250000000000:ℚ), (8740909260341/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1098580744441/10000000000000:ℚ), (1104863899293/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(68386674569899/10000000000000:ℚ), (68828693338287/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (68386674569899/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight22Data : MinorBoxPowers := ⟨⟨(270853240740,272133965343),(270853240740,272133965343)⟩,⟨(270853240740,272133965343),(270853240740,272133965343)⟩,⟨(65535527885389,65696992527796),(65535527885389,65696992527796)⟩,⟨(820694930220,828474561728),(820694930220,828474561728)⟩,⟨(235375978559559,235566165090721),(236354168318236,236545396092722)⟩⟩

theorem minor300Cell14Weight22 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(8799481/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight22First p hp y hy)
  have boundY : minorWeight p (18449/60000 : ℝ) y (37/20 : ℝ)≤minorWeight p (18449/60000 : ℝ) (18449/60000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (18449/60000 : ℝ) y,minorWeight_swap p (18449/60000 : ℝ) (18449/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18449/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (18449/60000:ℚ)) (RatInterval.point_contains (18449/60000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor300Cell14Weight22Data.range (RatInterval.point (18449/60000:ℚ)) (RatInterval.point (18449/60000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((8799481/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight23First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (18449/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (18449/60000 : ℝ)
  have h2 : (⟨(18449/60000:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18449/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(65535527885389/10000000000000:ℚ), (104054696621407/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) (right:=powerIntervalFromScaled (43/20:ℚ) (103736581786935,104054696621407)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65535527885389/10000000000000:ℚ), (104054696621409/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6920551744697/1000000000000:ℚ), (55148989209347/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(13542662037/500000000000:ℚ), (272133965343/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) (right:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1098580744441/10000000000000:ℚ), (1104863899293/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(68100653547677/10000000000000:ℚ), (109199397674253/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (68100653547677/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight23Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18449/60000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (18449/60000 : ℝ)
  have h0 : (⟨(18449/60000:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18449/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(13542662037/500000000000:ℚ), (272133965343/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) (right:=powerIntervalFromScaled (18449/60000:ℚ) (270853240740,272133965343)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(13542662037/500000000000:ℚ), (54426793069/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(286021022221/10000000000000:ℚ), (144231001633/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(65535527885389/10000000000000:ℚ), (16424248131949/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) (right:=powerIntervalFromScaled (37/20:ℚ) (65535527885389,65696992527796)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(265812101103137/10000000000000:ℚ), (66682447415713/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-266443768640631/10000000000000:ℚ), (-265523639099871/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-265523639099871/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight23Data : MinorBoxPowers := ⟨⟨(270853240740,272133965343),(270853240740,272133965343)⟩,⟨(65535527885389,65696992527796),(65535527885389,65696992527796)⟩,⟨(0,2),(0,2)⟩,⟨(5499116335504,5511539625932),(5499116335504,5511539625932)⟩,⟨(233764285643108,233952758864336),(234732156317515,234921658093600)⟩⟩

theorem minor300Cell14Weight23 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(235773383/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight23First p hp y hy)
  have boundY : minorWeight p (18449/60000 : ℝ) y (0 : ℝ)≤minorWeight p (18449/60000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (18449/60000 : ℝ) y,minorWeight_swap p (18449/60000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(18449/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (18449/60000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight23Data.range (RatInterval.point (18449/60000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((235773383/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell14CertifiedGain0 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 0 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 0 r j:ℝ)≤g := by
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
    have hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(50051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((987187339/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((987187339/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(50051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((987187339/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((987187339/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2286884431/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1867098879/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2286884431/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1867098879/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(50051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((987187339/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((987187339/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2286884431/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1867098879/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2286884431/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1867098879/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(50051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((987187339/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((987187339/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1175789/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(8413967/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(6089/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(6089/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((14657037/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5244301/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(6089/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(6089/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((14657037/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5244301/500000000 : ℝ) :=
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
    have hz : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2286884431/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1867098879/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2286884431/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1867098879/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(50051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((987187339/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((987187339/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(50051/60000:ℚ), (53011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(50051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((987187339/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((987187339/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(805977053/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(6089/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(6089/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((14657037/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5244301/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1175789/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(8413967/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(6089/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(6089/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((14657037/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5244301/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(6089/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(6089/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((14657037/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5244301/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(6089/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(6089/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((14657037/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5244301/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(6089/60000:ℚ), (10849/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(6089/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1175789/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(8413967/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((464552017/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(464552017/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((464552017/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(464552017/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(65189/60000:ℚ), (71749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((464552017/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((464552017/5000000000:ℚ):ℚ):ℝ)≤(464552017/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain1 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 1 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 1 r j:ℝ)≤g := by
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
    have hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(49051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((188784513/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((188784513/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(49051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((188784513/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((188784513/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2177109629/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(888737291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2177109629/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(888737291/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(49051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((188784513/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((188784513/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2177109629/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(888737291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2177109629/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(888737291/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(49051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((188784513/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((188784513/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((7141377/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(2555191/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4189/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4189/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((36967867/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(103337/7812500 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4189/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4189/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((36967867/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(103337/7812500 : ℝ) :=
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
    have hz : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2177109629/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(888737291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2177109629/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(888737291/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(49051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((188784513/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((188784513/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(49051/60000:ℚ), (54011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(49051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((188784513/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((188784513/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1541308113/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4189/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4189/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((36967867/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(103337/7812500 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((7141377/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(2555191/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4189/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4189/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((36967867/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(103337/7812500 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4189/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4189/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((36967867/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(103337/7812500 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4189/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4189/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((36967867/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(103337/7812500 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4189/60000:ℚ), (12749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((7141377/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(2555191/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(62389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((828044027/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(828044027/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(62389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((828044027/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(828044027/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(62389/60000:ℚ), (74549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(62389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((828044027/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((828044027/10000000000:ℚ):ℚ):ℝ)≤(828044027/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain2 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 2 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 2 r j:ℝ)≤g := by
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
    have hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(16017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((180622469/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((180622469/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(16017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((180622469/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((180622469/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2074177531/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1693436927/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2074177531/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1693436927/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(16017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((180622469/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((180622469/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2074177531/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1693436927/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2074177531/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1693436927/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(16017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((180622469/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((180622469/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10346481/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(18509901/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(763/20000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(763/20000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((11387929/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(162984449/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(763/20000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(763/20000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((11387929/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(162984449/10000000000 : ℝ) :=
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
    have hz : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2074177531/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1693436927/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2074177531/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1693436927/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(16017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((180622469/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((180622469/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(16017/20000:ℚ), (18337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(16017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((180622469/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((180622469/1000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1474670101/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(763/20000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(763/20000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((11387929/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(162984449/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10346481/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(18509901/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(763/20000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(763/20000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((11387929/625000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(162984449/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(763/20000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(763/20000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((11387929/625000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(162984449/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(763/20000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(763/20000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((11387929/625000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(162984449/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(763/20000:ℚ), (4883/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(763/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((10346481/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(18509901/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19863/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((741116841/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(741116841/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19863/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((741116841/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(741116841/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(19863/20000:ℚ), (25783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(19863/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((741116841/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((741116841/10000000000:ℚ):ℚ):ℝ)≤(741116841/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell14Weight24Corner0 : MinorBoxPowers := ⟨⟨(7239546152046,7242603746302),(7239546152046,7242603746302)⟩,⟨(7239546152046,7242603746302),(7239546152046,7242603746302)⟩,⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(7994780601587,8001535156859),(7994780601587,8001535156859)⟩,⟨(107609152273420,107674549719481),(107787522292952,107853073816582)⟩⟩
private theorem minor300Cell14Weight24Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (300292497/5000000000 : ℝ)≤minorWeight p (53989/60000 : ℝ) (53989/60000 : ℝ) (82949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (53989/60000:ℚ))
    (RatInterval.point_contains (53989/60000:ℚ)) (RatInterval.point_contains (82949/60000:ℚ))
  have h0 : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight24Corner0.range
    (RatInterval.point (53989/60000:ℚ)) (RatInterval.point (53989/60000:ℚ))
    (RatInterval.point (82949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight24Corner1 : MinorBoxPowers := ⟨⟨(7239546152046,7242603746302),(7239546152046,7242603746302)⟩,⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(12592835141535,12603836872529),(12592835141535,12603836872529)⟩,⟨(206207635054831,206367271583646),(206619217337142,206779277926409)⟩⟩
private theorem minor300Cell14Weight24Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (300292497/5000000000 : ℝ)≤minorWeight p (53989/60000 : ℝ) (82949/60000 : ℝ) (82949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (53989/60000:ℚ))
    (RatInterval.point_contains (82949/60000:ℚ)) (RatInterval.point_contains (82949/60000:ℚ))
  have h0 : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight24Corner1.range
    (RatInterval.point (53989/60000:ℚ)) (RatInterval.point (82949/60000:ℚ))
    (RatInterval.point (82949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight24Corner2 : MinorBoxPowers := ⟨⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(7239546152046,7242603746302),(7239546152046,7242603746302)⟩,⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(12592835141535,12603836872529),(12592835141535,12603836872529)⟩,⟨(206207635054831,206367271583646),(206619217337142,206779277926409)⟩⟩
private theorem minor300Cell14Weight24Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (300292497/5000000000 : ℝ)≤minorWeight p (82949/60000 : ℝ) (53989/60000 : ℝ) (82949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (82949/60000:ℚ))
    (RatInterval.point_contains (53989/60000:ℚ)) (RatInterval.point_contains (82949/60000:ℚ))
  have h0 : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight24Corner2.range
    (RatInterval.point (82949/60000:ℚ)) (RatInterval.point (53989/60000:ℚ))
    (RatInterval.point (82949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight24Corner3 : MinorBoxPowers := ⟨⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(26906466498337,26941347103854),(26906466498337,26941347103854)⟩,⟨(19818634023748,19870051703198),(19818634023748,19870051703198)⟩,⟨(328980287146239,329274296729686),(329694000854023,329988831148087)⟩⟩
private theorem minor300Cell14Weight24Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (300292497/5000000000 : ℝ)≤minorWeight p (82949/60000 : ℝ) (82949/60000 : ℝ) (82949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (82949/60000:ℚ))
    (RatInterval.point_contains (82949/60000:ℚ)) (RatInterval.point_contains (82949/60000:ℚ))
  have h0 : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight24Corner3.range
    (RatInterval.point (82949/60000:ℚ)) (RatInterval.point (82949/60000:ℚ))
    (RatInterval.point (82949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight24 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (300292497/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight24Corner0Sound p hp) (minor300Cell14Weight24Corner1Sound p hp) (minor300Cell14Weight24Corner2Sound p hp) (minor300Cell14Weight24Corner3Sound p hp)

private def minor300Cell14Weight25Corner0 : MinorBoxPowers := ⟨⟨(4160952388338,4165724395973),(4160952388338,4165724395973)⟩,⟨(7493188544458,7496015828525),(7493188544458,7496015828525)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(6678366548956,6688548395053),(6678366548956,6688548395053)⟩,⟨(45281904948500,45299396403659),(45319023427484,45336538719862)⟩⟩
private theorem minor300Cell14Weight25Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (636159147/5000000000 : ℝ)≤minorWeight p (15017/20000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15017/20000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((636159147/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight25Corner0.range
    (RatInterval.point (15017/20000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight25Corner1 : MinorBoxPowers := ⟨⟨(4160952388338,4165724395973),(4160952388338,4165724395973)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(8086460398278,8092944187040),(8086460398278,8092944187040)⟩,⟨(63478500128039,63508506001146),(63526856807574,63556897914412)⟩⟩
private theorem minor300Cell14Weight25Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (636159147/5000000000 : ℝ)≤minorWeight p (15017/20000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15017/20000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((636159147/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight25Corner1.range
    (RatInterval.point (15017/20000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight25Corner2 : MinorBoxPowers := ⟨⟨(9019840352767,9021056739128),(9019840352767,9021056739128)⟩,⟨(7493188544458,7496015828525),(7493188544458,7496015828525)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(8731010761584,8735482973160),(8731010761584,8735482973160)⟩,⟨(61171011536330,61199347212362),(61200576515814,61228933452346)⟩⟩
private theorem minor300Cell14Weight25Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (636159147/5000000000 : ℝ)≤minorWeight p (19337/20000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (19337/20000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((636159147/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight25Corner2.range
    (RatInterval.point (19337/20000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight25Corner3 : MinorBoxPowers := ⟨⟨(9019840352767,9021056739128),(9019840352767,9021056739128)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(10569674011911,10571892429527),(10569674011911,10571892429527)⟩,⟨(81480120842301,81523840279884),(81519752518975,81563503363677)⟩⟩
private theorem minor300Cell14Weight25Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (636159147/5000000000 : ℝ)≤minorWeight p (19337/20000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (19337/20000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((636159147/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight25Corner3.range
    (RatInterval.point (19337/20000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight25 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (636159147/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight25Corner0Sound p hp) (minor300Cell14Weight25Corner1Sound p hp) (minor300Cell14Weight25Corner2Sound p hp) (minor300Cell14Weight25Corner3Sound p hp)

private def minor300Cell14Weight26Corner0 : MinorBoxPowers := ⟨⟨(7493188544458,7496015828525),(7493188544458,7496015828525)⟩,⟨(7493188544458,7496015828525),(7493188544458,7496015828525)⟩,⟨(9019840352767,9021056739128),(9019840352767,9021056739128)⟩,⟨(8187809915459,8193989829829),(8187809915459,8193989829829)⟩,⟨(43270905838680,43287117654606),(43291624830989,43307849710770)⟩⟩
private theorem minor300Cell14Weight26Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (91923999/625000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (19337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (19337/20000:ℚ))
  have h0 : (((91923999/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (19337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight26Corner1 : MinorBoxPowers := ⟨⟨(7493188544458,7496015828525),(7493188544458,7496015828525)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(9019840352767,9021056739128),(9019840352767,9021056739128)⟩,⟨(9914160917140,9914483449207),(9914160917140,9914483449207)⟩,⟨(61171011536330,61199347212362),(61200576515814,61228933452346)⟩⟩
private theorem minor300Cell14Weight26Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (91923999/625000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (19337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (19337/20000:ℚ))
  have h0 : (((91923999/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (19337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight26Corner2 : MinorBoxPowers := ⟨⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(7493188544458,7496015828525),(7493188544458,7496015828525)⟩,⟨(9019840352767,9021056739128),(9019840352767,9021056739128)⟩,⟨(9914160917140,9914483449207),(9914160917140,9914483449207)⟩,⟨(61171011536330,61199347212362),(61200576515814,61228933452346)⟩⟩
private theorem minor300Cell14Weight26Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (91923999/625000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (19337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (19337/20000:ℚ))
  have h0 : (((91923999/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (19337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight26Corner3 : MinorBoxPowers := ⟨⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(13012938512575,13017424986051),(13012938512575,13017424986051)⟩,⟨(9019840352767,9021056739128),(9019840352767,9021056739128)⟩,⟨(11996229444507,12004502755419),(11996229444507,12004502755419)⟩,⟨(81480120842301,81523840279884),(81519752518975,81563503363677)⟩⟩
private theorem minor300Cell14Weight26Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (91923999/625000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (19337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (19337/20000:ℚ))
  have h0 : (((91923999/625000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (19337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight26 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (91923999/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight26Corner0Sound p hp) (minor300Cell14Weight26Corner1Sound p hp) (minor300Cell14Weight26Corner2Sound p hp) (minor300Cell14Weight26Corner3Sound p hp)

private theorem minor300Cell14Weight27First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (6783/20000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (6783/20000 : ℝ)
  have h2 : (⟨(6783/20000:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6783/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (367178637709/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(62341631208653/10000000000000:ℚ), (31245569988503/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) (right:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62341631208653/10000000000000:ℚ), (12571663722943/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65832762556337/10000000000000:ℚ), (33314908865799/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(365593927481/10000000000000:ℚ), (367178637709/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) (right:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(741424484931/5000000000000:ℚ), (1490745269099/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32171008643619/5000000000000:ℚ), (8143371095217/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32171008643619/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight27Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6783/20000 : ℝ)^p+(91/50 : ℝ)^p) (6783/20000 : ℝ) := by
  let v0 : ℝ := (6783/20000 : ℝ)
  have h0 : (⟨(6783/20000:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6783/20000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(365593927481/10000000000000:ℚ), (367178637709/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) (right:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(62341631208653/10000000000000:ℚ), (31245569988503/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) (right:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(31353612568067/5000000000000:ℚ), (12571663722943/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66218829743757/10000000000000:ℚ), (33314908865799/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(741424484931/5000000000000:ℚ), (1490745269099/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(32364042237329/5000000000000:ℚ), (8143371095217/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (32364042237329/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight27Data : MinorBoxPowers := ⟨⟨(365593927481,367178637709),(365593927481,367178637709)⟩,⟨(365593927481,367178637709),(365593927481,367178637709)⟩,⟨(62341631208653,62491139977006),(62341631208653,62491139977006)⟩,⟨(1010254192390,1019031307133),(1010254192390,1019031307133)⟩,⟨(217748916319341,217920522260134),(218631349145531,218803876805422)⟩⟩

theorem minor300Cell14Weight27 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(5849807/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight27First p hp y hy)
  have boundY : minorWeight p (6783/20000 : ℝ) y (91/50 : ℝ)≤minorWeight p (6783/20000 : ℝ) (6783/20000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (6783/20000 : ℝ) y,minorWeight_swap p (6783/20000 : ℝ) (6783/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6783/20000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (6783/20000:ℚ)) (RatInterval.point_contains (6783/20000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor300Cell14Weight27Data.range (RatInterval.point (6783/20000:ℚ)) (RatInterval.point (6783/20000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((5849807/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight28First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (6783/20000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (6783/20000 : ℝ)
  have h2 : (⟨(6783/20000:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6783/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(62341631208653/10000000000000:ℚ), (6785109921137/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) (right:=powerIntervalFromScaled (109/50:ℚ) (108223866150995,108561758738192)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62341631208653/10000000000000:ℚ), (54280879369097/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65832762556337/10000000000000:ℚ), (57537732131243/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(365593927481/10000000000000:ℚ), (367178637709/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) (right:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(741424484931/5000000000000:ℚ), (1490745269099/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32171008643619/5000000000000:ℚ), (7099538455789/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32171008643619/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight28Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6783/20000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (6783/20000 : ℝ)
  have h0 : (⟨(6783/20000:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6783/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(365593927481/10000000000000:ℚ), (367178637709/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) (right:=powerIntervalFromScaled (6783/20000:ℚ) (365593927481,367178637709)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(365593927481/10000000000000:ℚ), (367178637711/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(386067187419/10000000000000:ℚ), (194604677987/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(62341631208653/10000000000000:ℚ), (31245569988503/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) (right:=powerIntervalFromScaled (91/50:ℚ) (62341631208653,62491139977006)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(31607207022787/1250000000000:ℚ), (50742805661329/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-126663980559613/5000000000000:ℚ), (-126234223413161/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-126234223413161/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight28Data : MinorBoxPowers := ⟨⟨(365593927481,367178637709),(365593927481,367178637709)⟩,⟨(62341631208653,62491139977006),(62341631208653,62491139977006)⟩,⟨(0,2),(0,2)⟩,⟨(5996405612071,6007989280314),(5996405612071,6007989280314)⟩,⟨(215641734237575,215811142893475),(216511595960375,216681911037280)⟩⟩

theorem minor300Cell14Weight28 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(55721953/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight28First p hp y hy)
  have boundY : minorWeight p (6783/20000 : ℝ) y (0 : ℝ)≤minorWeight p (6783/20000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (6783/20000 : ℝ) y,minorWeight_swap p (6783/20000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(6783/20000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (6783/20000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight28Data.range (RatInterval.point (6783/20000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((55721953/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight29Corner0 : MinorBoxPowers := ⟨⟨(6150886440797,6154795214855),(6150886440797,6154795214855)⟩,⟨(6150886440797,6154795214855),(6150886440797,6154795214855)⟩,⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(7141243432042,7150322570986),(7141243432042,7150322570986)⟩,⟨(110652350616821,110720387069450),(110874050041012,110942279591670)⟩⟩
private theorem minor300Cell14Weight29Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (527082443/10000000000 : ℝ)≤minorWeight p (17063/20000 : ℝ) (17063/20000 : ℝ) (28583/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17063/20000:ℚ))
    (RatInterval.point_contains (17063/20000:ℚ)) (RatInterval.point_contains (28583/20000:ℚ))
  have h0 : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight29Corner0.range
    (RatInterval.point (17063/20000:ℚ)) (RatInterval.point (17063/20000:ℚ))
    (RatInterval.point (28583/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight29Corner1 : MinorBoxPowers := ⟨⟨(6150886440797,6154795214855),(6150886440797,6154795214855)⟩,⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(12328918691544,12338699893426),(12328918691544,12338699893426)⟩,⟨(233191500375113,233379365381108),(233720306970264,233908733479748)⟩⟩
private theorem minor300Cell14Weight29Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (527082443/10000000000 : ℝ)≤minorWeight p (17063/20000 : ℝ) (28583/20000 : ℝ) (28583/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17063/20000:ℚ))
    (RatInterval.point_contains (28583/20000:ℚ)) (RatInterval.point_contains (28583/20000:ℚ))
  have h0 : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight29Corner1.range
    (RatInterval.point (17063/20000:ℚ)) (RatInterval.point (28583/20000:ℚ))
    (RatInterval.point (28583/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight29Corner2 : MinorBoxPowers := ⟨⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(6150886440797,6154795214855),(6150886440797,6154795214855)⟩,⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(12328918691544,12338699893426),(12328918691544,12338699893426)⟩,⟨(233191500375113,233379365381108),(233720306970264,233908733479748)⟩⟩
private theorem minor300Cell14Weight29Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (527082443/10000000000 : ℝ)≤minorWeight p (28583/20000 : ℝ) (17063/20000 : ℝ) (28583/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28583/20000:ℚ))
    (RatInterval.point_contains (17063/20000:ℚ)) (RatInterval.point_contains (28583/20000:ℚ))
  have h0 : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight29Corner2.range
    (RatInterval.point (28583/20000:ℚ)) (RatInterval.point (17063/20000:ℚ))
    (RatInterval.point (28583/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight29Corner3 : MinorBoxPowers := ⟨⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(29779527212076,29822092280964),(29779527212076,29822092280964)⟩,⟨(21258094945190,21318908465839),(21258094945190,21318908465839)⟩,⟨(389829075322976,390194398225553),(390761590688016,391128026446701)⟩⟩
private theorem minor300Cell14Weight29Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (527082443/10000000000 : ℝ)≤minorWeight p (28583/20000 : ℝ) (28583/20000 : ℝ) (28583/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28583/20000:ℚ))
    (RatInterval.point_contains (28583/20000:ℚ)) (RatInterval.point_contains (28583/20000:ℚ))
  have h0 : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight29Corner3.range
    (RatInterval.point (28583/20000:ℚ)) (RatInterval.point (28583/20000:ℚ))
    (RatInterval.point (28583/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight29 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (527082443/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight29Corner0Sound p hp) (minor300Cell14Weight29Corner1Sound p hp) (minor300Cell14Weight29Corner2Sound p hp) (minor300Cell14Weight29Corner3Sound p hp)

private def minor300Cell14Weight30Corner0 : MinorBoxPowers := ⟨⟨(3884738908766,3889543360314),(3884738908766,3889543360314)⟩,⟨(7121614940777,7124775689422),(7121614940777,7124775689422)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(6407449766990,6418221483193),(6407449766990,6418221483193)⟩,⟨(44997459776197,45014768821624),(45038465482421,45055800795779)⟩⟩
private theorem minor300Cell14Weight30Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1204253267/10000000000 : ℝ)≤minorWeight p (44051/60000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (44051/60000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1204253267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight30Corner0.range
    (RatInterval.point (44051/60000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight30Corner1 : MinorBoxPowers := ⟨⟨(3884738908766,3889543360314),(3884738908766,3889543360314)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(8011554794494,8018260103305),(8011554794494,8018260103305)⟩,⟨(66438879247385,66471059225009),(66494936987808,66527158464775)⟩⟩
private theorem minor300Cell14Weight30Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1204253267/10000000000 : ℝ)≤minorWeight p (44051/60000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (44051/60000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1204253267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight30Corner1.range
    (RatInterval.point (44051/60000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight30Corner2 : MinorBoxPowers := ⟨⟨(9504123587243,9504755468808),(9504123587243,9504755468808)⟩,⟨(7121614940777,7124775689422),(7121614940777,7124775689422)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(8735364766723,8739822765807),(8735364766723,8739822765807)⟩,⟨(63502727113618,63532750637858),(63535141352210,63565188496293)⟩⟩
private theorem minor300Cell14Weight30Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1204253267/10000000000 : ℝ)≤minorWeight p (59011/60000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59011/60000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1204253267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight30Corner2.range
    (RatInterval.point (59011/60000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight30Corner3 : MinorBoxPowers := ⟨⟨(9504123587243,9504755468808),(9504123587243,9504755468808)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(10918627905959,10922263306543),(10918627905959,10922263306543)⟩,⟨(87775254204513,87824022676758),(87821229491079,87870035273430)⟩⟩
private theorem minor300Cell14Weight30Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1204253267/10000000000 : ℝ)≤minorWeight p (59011/60000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59011/60000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1204253267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight30Corner3.range
    (RatInterval.point (59011/60000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight30 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1204253267/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight30Corner0Sound p hp) (minor300Cell14Weight30Corner1Sound p hp) (minor300Cell14Weight30Corner2Sound p hp) (minor300Cell14Weight30Corner3Sound p hp)

private def minor300Cell14Weight31Corner0 : MinorBoxPowers := ⟨⟨(7121614940777,7124775689422),(7121614940777,7124775689422)⟩,⟨(7121614940777,7124775689422),(7121614940777,7124775689422)⟩,⟨(9504123587243,9504755468808),(9504123587243,9504755468808)⟩,⟨(7904325840017,7911343667168),(7904325840017,7911343667168)⟩,⟨(42493225181821,42508948496723),(42514040384258,42529776727117)⟩⟩
private theorem minor300Cell14Weight31Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1405207083/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (59011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (59011/60000:ℚ))
  have h0 : (((1405207083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (59011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight31Corner1 : MinorBoxPowers := ⟨⟨(7121614940777,7124775689422),(7121614940777,7124775689422)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(9504123587243,9504755468808),(9504123587243,9504755468808)⟩,⟨(9883173787343,9883612065446),(9883173787343,9883612065446)⟩,⟨(63502727113618,63532750637858),(63535141352210,63565188496293)⟩⟩
private theorem minor300Cell14Weight31Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1405207083/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (59011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (59011/60000:ℚ))
  have h0 : (((1405207083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (59011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight31Corner2 : MinorBoxPowers := ⟨⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(7121614940777,7124775689422),(7121614940777,7124775689422)⟩,⟨(9504123587243,9504755468808),(9504123587243,9504755468808)⟩,⟨(9883173787343,9883612065446),(9883173787343,9883612065446)⟩,⟨(63502727113618,63532750637858),(63535141352210,63565188496293)⟩⟩
private theorem minor300Cell14Weight31Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1405207083/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (59011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (59011/60000:ℚ))
  have h0 : (((1405207083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (59011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight31Corner3 : MinorBoxPowers := ⟨⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(13567977716096,13573397595446),(13567977716096,13573397595446)⟩,⟨(9504123587243,9504755468808),(9504123587243,9504755468808)⟩,⟨(12347559601740,12357426311594),(12347559601740,12357426311594)⟩,⟨(87775254204513,87824022676758),(87821229491079,87870035273430)⟩⟩
private theorem minor300Cell14Weight31Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1405207083/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (59011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (59011/60000:ℚ))
  have h0 : (((1405207083/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (59011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight31 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1405207083/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight31Corner0Sound p hp) (minor300Cell14Weight31Corner1Sound p hp) (minor300Cell14Weight31Corner2Sound p hp) (minor300Cell14Weight31Corner3Sound p hp)

private theorem minor300Cell14Weight32First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (22249/60000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (22249/60000 : ℝ)
  have h2 : (⟨(22249/60000:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22249/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (241168542657/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14813540573917/2500000000000:ℚ), (14848079475313/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) (right:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14813540573917/2500000000000:ℚ), (29937327493283/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2502895815369/400000000000:ℚ), (198334794643/31250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(240213436333/5000000000000:ℚ), (241168542657/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) (right:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1948611395533/10000000000000:ℚ), (15666308531/80000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1212282136357/200000000000:ℚ), (61518522890227/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1212282136357/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight32Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22249/60000 : ℝ)^p+(179/100 : ℝ)^p) (22249/60000 : ℝ) := by
  let v0 : ℝ := (22249/60000 : ℝ)
  have h0 : (⟨(22249/60000:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22249/60000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(240213436333/5000000000000:ℚ), (241168542657/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) (right:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(14813540573917/2500000000000:ℚ), (14848079475313/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) (right:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29867294584167/5000000000000:ℚ), (29937327493283/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(394248288511/62500000000:ℚ), (198334794643/31250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1948611395533/10000000000000:ℚ), (15666308531/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(12224287519077/2000000000000:ℚ), (61518522890227/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (12224287519077/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight32Data : MinorBoxPowers := ⟨⟨(480426872666,482337085314),(480426872666,482337085314)⟩,⟨(480426872666,482337085314),(480426872666,482337085314)⟩,⟨(59254162295668,59392317901252),(59254162295668,59392317901252)⟩,⟨(1220724330754,1230451009160),(1220724330754,1230451009160)⟩,⟨(201497937643650,201652736764071),(202293295465629,202448909551581)⟩⟩

theorem minor300Cell14Weight32 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(7633149/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight32First p hp y hy)
  have boundY : minorWeight p (22249/60000 : ℝ) y (179/100 : ℝ)≤minorWeight p (22249/60000 : ℝ) (22249/60000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (22249/60000 : ℝ) y,minorWeight_swap p (22249/60000 : ℝ) (22249/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22249/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (22249/60000:ℚ)) (RatInterval.point_contains (22249/60000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor300Cell14Weight32Data.range (RatInterval.point (22249/60000:ℚ)) (RatInterval.point (22249/60000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((7633149/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight33First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (22249/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (22249/60000 : ℝ)
  have h2 : (⟨(22249/60000:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22249/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14813540573917/2500000000000:ℚ), (7074901125767/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) (right:=powerIntervalFromScaled (221/100:ℚ) (112839924884568,113198418012272)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14813540573917/2500000000000:ℚ), (56599209006137/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2502895815369/400000000000:ℚ), (119990323093011/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(240213436333/5000000000000:ℚ), (241168542657/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) (right:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1948611395533/10000000000000:ℚ), (15666308531/80000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1212282136357/200000000000:ℚ), (59020855848739/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1212282136357/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight33Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22249/60000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (22249/60000 : ℝ)
  have h0 : (⟨(22249/60000:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22249/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(240213436333/5000000000000:ℚ), (241168542657/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) (right:=powerIntervalFromScaled (22249/60000:ℚ) (480426872666,482337085314)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(240213436333/5000000000000:ℚ), (120584271329/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(101466155507/2000000000000:ℚ), (102255462087/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(14813540573917/2500000000000:ℚ), (14848079475313/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) (right:=powerIntervalFromScaled (179/100:ℚ) (59254162295668,59392317901252)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(240334882271229/10000000000000:ℚ), (60283202669771/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-240625479901549/10000000000000:ℚ), (-119911802480397/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-119911802480397/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight33Data : MinorBoxPowers := ⟨⟨(480426872666,482337085314),(480426872666,482337085314)⟩,⟨(59254162295668,59392317901252),(59254162295668,59392317901252)⟩,⟨(0,2),(0,2)⟩,⟨(6476390293572,6487015925443),(6476390293572,6487015925443)⟩,⟨(198815915203594,198967972125013),(199596351134732,199749205052885)⟩⟩

theorem minor300Cell14Weight33 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(10196329/312500000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight33First p hp y hy)
  have boundY : minorWeight p (22249/60000 : ℝ) y (0 : ℝ)≤minorWeight p (22249/60000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (22249/60000 : ℝ) y,minorWeight_swap p (22249/60000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(22249/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (22249/60000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight33Data.range (RatInterval.point (22249/60000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((10196329/312500000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight34Corner0 : MinorBoxPowers := ⟨⟨(5178236886851,5182693579629),(5178236886851,5182693579629)⟩,⟨(5178236886851,5182693579629),(5178236886851,5182693579629)⟩,⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(6338437919996,6349353074033),(6338437919996,6349353074033)⟩,⟨(115655234941956,115727656094683),(115924451864630,115997110560676)⟩⟩
private theorem minor300Cell14Weight34Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (452527827/10000000000 : ℝ)≤minorWeight p (48389/60000 : ℝ) (48389/60000 : ℝ) (88549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48389/60000:ℚ))
    (RatInterval.point_contains (48389/60000:ℚ)) (RatInterval.point_contains (88549/60000:ℚ))
  have h0 : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight34Corner0.range
    (RatInterval.point (48389/60000:ℚ)) (RatInterval.point (48389/60000:ℚ))
    (RatInterval.point (88549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight34Corner1 : MinorBoxPowers := ⟨⟨(5178236886851,5182693579629),(5178236886851,5182693579629)⟩,⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(12018851370562,12027226112210),(12018851370562,12027226112210)⟩,⟨(264703402323861,264925240534127),(265371072950065,265593641799103)⟩⟩
private theorem minor300Cell14Weight34Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (452527827/10000000000 : ℝ)≤minorWeight p (48389/60000 : ℝ) (88549/60000 : ℝ) (88549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48389/60000:ℚ))
    (RatInterval.point_contains (88549/60000:ℚ)) (RatInterval.point_contains (88549/60000:ℚ))
  have h0 : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight34Corner1.range
    (RatInterval.point (48389/60000:ℚ)) (RatInterval.point (88549/60000:ℚ))
    (RatInterval.point (88549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight34Corner2 : MinorBoxPowers := ⟨⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(5178236886851,5182693579629),(5178236886851,5182693579629)⟩,⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(12018851370562,12027226112210),(12018851370562,12027226112210)⟩,⟨(264703402323861,264925240534127),(265371072950065,265593641799103)⟩⟩
private theorem minor300Cell14Weight34Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (452527827/10000000000 : ℝ)≤minorWeight p (88549/60000 : ℝ) (48389/60000 : ℝ) (88549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (88549/60000:ℚ))
    (RatInterval.point_contains (48389/60000:ℚ)) (RatInterval.point_contains (88549/60000:ℚ))
  have h0 : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight34Corner2.range
    (RatInterval.point (88549/60000:ℚ)) (RatInterval.point (48389/60000:ℚ))
    (RatInterval.point (88549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight34Corner3 : MinorBoxPowers := ⟨⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(32852093243254,32903278728004),(32852093243254,32903278728004)⟩,⟨(22750788400553,22821737749902),(22750788400553,22821737749902)⟩,⟨(459420243243075,459870097670431),(460618249032623,461069583563090)⟩⟩
private theorem minor300Cell14Weight34Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (452527827/10000000000 : ℝ)≤minorWeight p (88549/60000 : ℝ) (88549/60000 : ℝ) (88549/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (88549/60000:ℚ))
    (RatInterval.point_contains (88549/60000:ℚ)) (RatInterval.point_contains (88549/60000:ℚ))
  have h0 : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight34Corner3.range
    (RatInterval.point (88549/60000:ℚ)) (RatInterval.point (88549/60000:ℚ))
    (RatInterval.point (88549/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight34 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (452527827/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight34Corner0Sound p hp) (minor300Cell14Weight34Corner1Sound p hp) (minor300Cell14Weight34Corner2Sound p hp) (minor300Cell14Weight34Corner3Sound p hp)

private def minor300Cell14Weight35Corner0 : MinorBoxPowers := ⟨⟨(3621144870410,3625956352146),(3621144870410,3625956352146)⟩,⟨(6762651021843,6766109876006),(6762651021843,6766109876006)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(6142335658363,6153642851946),(6142335658363,6153642851946)⟩,⟨(44838880401484,44856087952285),(44883793459754,44901029741451)⟩⟩
private theorem minor300Cell14Weight35Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (142216351/1250000000 : ℝ)≤minorWeight p (43051/60000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (43051/60000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((142216351/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight35Corner0.range
    (RatInterval.point (43051/60000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight35Corner1 : MinorBoxPowers := ⟨⟨(3621144870410,3625956352146),(3621144870410,3625956352146)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(7931457785256,7938397050794),(7931457785256,7938397050794)⟩,⟨(69613975742722,69648525002851),(69678358363398,69712956055544)⟩⟩
private theorem minor300Cell14Weight35Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (142216351/1250000000 : ℝ)≤minorWeight p (43051/60000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (43051/60000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((142216351/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight35Corner1.range
    (RatInterval.point (43051/60000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight35Corner2 : MinorBoxPowers := ⟨⟨(10005603722649,10005611059425),(10005603722649,10005611059425)⟩,⟨(6762651021843,6766109876006),(6762651021843,6766109876006)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(8734459242751,8738920198350),(8734459242751,8738920198350)⟩,⟨(66031982038316,66063861154819),(66067284436050,66099189629898)⟩⟩
private theorem minor300Cell14Weight35Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (142216351/1250000000 : ℝ)≤minorWeight p (60011/60000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (60011/60000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((142216351/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight35Corner2.range
    (RatInterval.point (60011/60000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight35Corner3 : MinorBoxPowers := ⟨⟨(10005603722649,10005611059425),(10005603722649,10005611059425)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(11273487915820,11278607782792),(11273487915820,11278607782792)⟩,⟨(94458007515265,94512262275256),(94510962351581,94565261080411)⟩⟩
private theorem minor300Cell14Weight35Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (142216351/1250000000 : ℝ)≤minorWeight p (60011/60000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (60011/60000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((142216351/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight35Corner3.range
    (RatInterval.point (60011/60000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight35 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (142216351/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight35Corner0Sound p hp) (minor300Cell14Weight35Corner1Sound p hp) (minor300Cell14Weight35Corner2Sound p hp) (minor300Cell14Weight35Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell14CertifiedGain3 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 3 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 3 r j:ℝ)≤g := by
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
    have hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((988784103/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1614561423/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((988784103/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1614561423/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((988784103/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1614561423/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((988784103/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1614561423/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1808449/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(25882587/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(389/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(389/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((55159807/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(39472457/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(389/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(389/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((55159807/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(39472457/2000000000 : ℝ) :=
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
    have hz : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((988784103/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1614561423/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((988784103/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1614561423/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(47051/60000:ℚ), (56011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1729175611/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1411764321/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(389/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(389/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((55159807/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(39472457/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1808449/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(25882587/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(389/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(389/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((55159807/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(39472457/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(389/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(389/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((55159807/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(39472457/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(389/60000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(389/60000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((55159807/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(39472457/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(389/60000:ℚ), (16549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1808449/625000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(25882587/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(56789/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((41621041/625000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((41621041/625000000:ℚ):ℚ):ℝ)≤(41621041/625000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(56789/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((41621041/625000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((41621041/625000000:ℚ):ℚ):ℝ)≤(41621041/625000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(56789/60000:ℚ), (80149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(56789/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((41621041/625000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((41621041/625000000:ℚ):ℚ):ℝ)≤(41621041/625000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain4 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 4 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 4 r j:ℝ)≤g := by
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
    have hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(46051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102703649/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102703649/625000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(46051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102703649/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102703649/625000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((235851/1250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1540461361/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((235851/1250000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1540461361/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(46051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102703649/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102703649/625000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((235851/1250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1540461361/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((235851/1250000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1540461361/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(46051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102703649/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102703649/625000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((19674587/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(8799481/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((263580537/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(235773383/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((263580537/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(235773383/10000000000 : ℝ) :=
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
    have hz : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((235851/1250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1540461361/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((235851/1250000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1540461361/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(46051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102703649/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102703649/625000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(46051/60000:ℚ), (57011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(46051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102703649/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102703649/625000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(5366473/40000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((263580537/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(235773383/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((19674587/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(8799481/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((263580537/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(235773383/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((263580537/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(235773383/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((263580537/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(235773383/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (18449/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((19674587/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(8799481/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(53989/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((300292497/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(300292497/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(53989/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((300292497/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(300292497/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(53989/60000:ℚ), (82949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(53989/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((300292497/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((300292497/5000000000:ℚ):ℚ):ℝ)≤(300292497/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain5 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/2:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 5 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 5 r j:ℝ)≤g := by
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
    have hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(15017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(15017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((360292969/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(91923999/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((360292969/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(91923999/625000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(15017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((360292969/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(91923999/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((360292969/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(91923999/625000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(15017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((418543/80000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5849807/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((311469049/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(55721953/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((311469049/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(55721953/2000000000 : ℝ) :=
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
    have hz : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((360292969/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(91923999/625000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((360292969/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(91923999/625000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(15017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(15017/20000:ℚ), (19337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(15017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1558377507/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(636159147/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((311469049/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(55721953/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((418543/80000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5849807/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((311469049/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(55721953/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((311469049/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(55721953/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((311469049/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(55721953/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (6783/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((418543/80000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(5849807/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17063/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((527082443/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(527082443/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17063/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((527082443/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(527082443/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17063/20000:ℚ), (28583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17063/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((527082443/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((527082443/10000000000:ℚ):ℚ):ℝ)≤(527082443/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell14Weight36Corner0 : MinorBoxPowers := ⟨⟨(6762651021843,6766109876006),(6762651021843,6766109876006)⟩,⟨(6762651021843,6766109876006),(6762651021843,6766109876006)⟩,⟨(10005603722649,10005611059425),(10005603722649,10005611059425)⟩,⟨(7626113505905,7633916469552),(7626113505905,7633916469552)⟩,⟨(41847333021998,41862653384525),(41867936105966,41883269282950)⟩⟩
private theorem minor300Cell14Weight36Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (671717777/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (60011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (60011/60000:ℚ))
  have h0 : (((671717777/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (60011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight36Corner1 : MinorBoxPowers := ⟨⟨(6762651021843,6766109876006),(6762651021843,6766109876006)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(10005603722649,10005611059425),(10005603722649,10005611059425)⟩,⟨(9847426240098,9847997591985),(9847426240098,9847997591985)⟩,⟨(66031982038316,66063861154819),(66067284436050,66099189629898)⟩⟩
private theorem minor300Cell14Weight36Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (671717777/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (60011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (60011/60000:ℚ))
  have h0 : (((671717777/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (60011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight36Corner2 : MinorBoxPowers := ⟨⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(6762651021843,6766109876006),(6762651021843,6766109876006)⟩,⟨(10005603722649,10005611059425),(10005603722649,10005611059425)⟩,⟨(9847426240098,9847997591985),(9847426240098,9847997591985)⟩,⟨(66031982038316,66063861154819),(66067284436050,66099189629898)⟩⟩
private theorem minor300Cell14Weight36Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (671717777/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (60011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (60011/60000:ℚ))
  have h0 : (((671717777/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (60011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight36Corner3 : MinorBoxPowers := ⟨⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(14138725970207,14145136716047),(14138725970207,14145136716047)⟩,⟨(10005603722649,10005611059425),(10005603722649,10005611059425)⟩,⟨(12704233398222,12715756653648),(12704233398222,12715756653648)⟩,⟨(94458007515265,94512262275256),(94510962351581,94565261080411)⟩⟩
private theorem minor300Cell14Weight36Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (671717777/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (60011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (60011/60000:ℚ))
  have h0 : (((671717777/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (60011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight36 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (671717777/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight36Corner0Sound p hp) (minor300Cell14Weight36Corner1Sound p hp) (minor300Cell14Weight36Corner2Sound p hp) (minor300Cell14Weight36Corner3Sound p hp)

private theorem minor300Cell14Weight37First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (24149/60000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (24149/60000 : ℝ)
  have h2 : (⟨(24149/60000:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24149/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (619597398803/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(56271269465847/10000000000000:ℚ), (28199328571161/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) (right:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56271269465847/10000000000000:ℚ), (456146036329/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29711230277967/5000000000000:ℚ), (60439349813593/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(308672956567/5000000000000:ℚ), (619597398803/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) (right:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2503955023671/10000000000000:ℚ), (2515565439141/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56906895116793/10000000000000:ℚ), (28967697394961/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56906895116793/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight37Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((24149/60000 : ℝ)^p+(44/25 : ℝ)^p) (24149/60000 : ℝ) := by
  let v0 : ℝ := (24149/60000 : ℝ)
  have h0 : (⟨(24149/60000:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24149/60000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(308672956567/5000000000000:ℚ), (619597398803/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) (right:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(56271269465847/10000000000000:ℚ), (28199328571161/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) (right:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56888615378981/10000000000000:ℚ), (456146036329/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60074377840203/10000000000000:ℚ), (60439349813593/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2503955023671/10000000000000:ℚ), (2515565439141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(28779406200531/5000000000000:ℚ), (28967697394961/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (28779406200531/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight37Data : MinorBoxPowers := ⟨⟨(617345913134,619597398803),(617345913134,619597398803)⟩,⟨(617345913134,619597398803),(617345913134,619597398803)⟩,⟨(56271269465847,56398657142322),(56271269465847,56398657142322)⟩,⟨(1452330809075,1462943545507),(1452330809075,1462943545507)⟩,⟨(186564321406471,186703971577118),(187280633149480,187421003162210)⟩⟩

theorem minor300Cell14Weight37 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(78414969/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight37First p hp y hy)
  have boundY : minorWeight p (24149/60000 : ℝ) y (44/25 : ℝ)≤minorWeight p (24149/60000 : ℝ) (24149/60000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (24149/60000 : ℝ) y,minorWeight_swap p (24149/60000 : ℝ) (24149/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(24149/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (24149/60000:ℚ)) (RatInterval.point_contains (24149/60000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor300Cell14Weight37Data.range (RatInterval.point (24149/60000:ℚ)) (RatInterval.point (24149/60000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((78414969/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight38First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (24149/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (24149/60000 : ℝ)
  have h2 : (⟨(24149/60000:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24149/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(56271269465847/10000000000000:ℚ), (58983282835577/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) (right:=powerIntervalFromScaled (56/25:ℚ) (117586630065654,117966565671154)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56271269465847/10000000000000:ℚ), (29491641417789/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29711230277967/5000000000000:ℚ), (62522279805713/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(308672956567/5000000000000:ℚ), (619597398803/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) (right:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2503955023671/10000000000000:ℚ), (2515565439141/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56906895116793/10000000000000:ℚ), (24508120917551/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56906895116793/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight38Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((24149/60000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (24149/60000 : ℝ)
  have h0 : (⟨(24149/60000:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24149/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(308672956567/5000000000000:ℚ), (619597398803/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) (right:=powerIntervalFromScaled (24149/60000:ℚ) (617345913134,619597398803)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(308672956567/5000000000000:ℚ), (123919479761/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(651917284269/10000000000000:ℚ), (328386621367/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(56271269465847/10000000000000:ℚ), (28199328571161/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) (right:=powerIntervalFromScaled (44/25:ℚ) (56271269465847,56398657142322)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(9129450758139/400000000000:ℚ), (57244636999457/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-228326630713559/10000000000000:ℚ), (-227579495710741/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-227579495710741/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight38Data : MinorBoxPowers := ⟨⟨(617345913134,619597398803),(617345913134,619597398803)⟩,⟨(56271269465847,56398657142322),(56271269465847,56398657142322)⟩,⟨(0,2),(0,2)⟩,⟨(6938669519747,6948245595550),(6938669519747,6948245595550)⟩,⟨(183226148937894,183362453812536),(183925134985544,184062139058662)⟩⟩

theorem minor300Cell14Weight38 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(379216921/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight38First p hp y hy)
  have boundY : minorWeight p (24149/60000 : ℝ) y (0 : ℝ)≤minorWeight p (24149/60000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (24149/60000 : ℝ) y,minorWeight_swap p (24149/60000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(24149/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (24149/60000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight38Data.range (RatInterval.point (24149/60000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((379216921/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight39Corner0 : MinorBoxPowers := ⟨⟨(4314882519984,4319625940316),(4314882519984,4319625940316)⟩,⟨(4314882519984,4319625940316),(4314882519984,4319625940316)⟩,⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(5586022608721,5598310969897),(5586022608721,5598310969897)⟩,⟨(122689047492914,122767726495095),(123011490969809,123090459364339)⟩⟩
private theorem minor300Cell14Weight39Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (385771869/10000000000 : ℝ)≤minorWeight p (45589/60000 : ℝ) (45589/60000 : ℝ) (91349/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (45589/60000:ℚ))
    (RatInterval.point_contains (45589/60000:ℚ)) (RatInterval.point_contains (91349/60000:ℚ))
  have h0 : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight39Corner0.range
    (RatInterval.point (45589/60000:ℚ)) (RatInterval.point (45589/60000:ℚ))
    (RatInterval.point (91349/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight39Corner1 : MinorBoxPowers := ⟨⟨(4314882519984,4319625940316),(4314882519984,4319625940316)⟩,⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(11662831442995,11669628873105),(11662831442995,11669628873105)⟩,⟨(301229384872510,301491799396089),(302061216940930,302324569297831)⟩⟩
private theorem minor300Cell14Weight39Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (385771869/10000000000 : ℝ)≤minorWeight p (45589/60000 : ℝ) (91349/60000 : ℝ) (91349/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (45589/60000:ℚ))
    (RatInterval.point_contains (91349/60000:ℚ)) (RatInterval.point_contains (91349/60000:ℚ))
  have h0 : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight39Corner1.range
    (RatInterval.point (45589/60000:ℚ)) (RatInterval.point (91349/60000:ℚ))
    (RatInterval.point (91349/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight39Corner2 : MinorBoxPowers := ⟨⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(4314882519984,4319625940316),(4314882519984,4319625940316)⟩,⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(11662831442995,11669628873105),(11662831442995,11669628873105)⟩,⟨(301229384872510,301491799396089),(302061216940930,302324569297831)⟩⟩
private theorem minor300Cell14Weight39Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (385771869/10000000000 : ℝ)≤minorWeight p (91349/60000 : ℝ) (45589/60000 : ℝ) (91349/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (91349/60000:ℚ))
    (RatInterval.point_contains (45589/60000:ℚ)) (RatInterval.point_contains (91349/60000:ℚ))
  have h0 : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight39Corner2.range
    (RatInterval.point (91349/60000:ℚ)) (RatInterval.point (45589/60000:ℚ))
    (RatInterval.point (91349/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight39Corner3 : MinorBoxPowers := ⟨⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(36131050099801,36191850903090),(36131050099801,36191850903090)⟩,⟨(24296906334640,24378748095888),(24296906334640,24378748095888)⟩,⟨(538672823004651,539222222767347),(540190002690575,540741338745773)⟩⟩
private theorem minor300Cell14Weight39Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (385771869/10000000000 : ℝ)≤minorWeight p (91349/60000 : ℝ) (91349/60000 : ℝ) (91349/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (91349/60000:ℚ))
    (RatInterval.point_contains (91349/60000:ℚ)) (RatInterval.point_contains (91349/60000:ℚ))
  have h0 : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight39Corner3.range
    (RatInterval.point (91349/60000:ℚ)) (RatInterval.point (91349/60000:ℚ))
    (RatInterval.point (91349/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight39 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (385771869/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight39Corner0Sound p hp) (minor300Cell14Weight39Corner1Sound p hp) (minor300Cell14Weight39Corner2Sound p hp) (minor300Cell14Weight39Corner3Sound p hp)

private def minor300Cell14Weight40Corner0 : MinorBoxPowers := ⟨⟨(3369866821302,3374661659501),(3369866821302,3374661659501)⟩,⟨(6416072885890,6419795949365),(6416072885890,6419795949365)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(5883010943406,5894800226162),(5883010943406,5894800226162)⟩,⟨(44804709690805,44821895390302),(44853578253683,44870795205437)⟩⟩
private theorem minor300Cell14Weight40Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (536503111/5000000000 : ℝ)≤minorWeight p (14017/20000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (14017/20000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((536503111/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight40Corner0.range
    (RatInterval.point (14017/20000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight40Corner1 : MinorBoxPowers := ⟨⟨(3369866821302,3374661659501),(3369866821302,3374661659501)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(7846178707477,7853363720127),(7846178707477,7853363720127)⟩,⟨(73012762142258,73049888642444),(73086146427819,73123329027495)⟩⟩
private theorem minor300Cell14Weight40Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (536503111/5000000000 : ℝ)≤minorWeight p (14017/20000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (14017/20000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((536503111/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight40Corner1.range
    (RatInterval.point (14017/20000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight40Corner2 : MinorBoxPowers := ⟨⟨(10523908534885,10524611960174),(10523908534885,10524611960174)⟩,⟨(6416072885890,6419795949365),(6416072885890,6419795949365)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(8728294282281,8732775356944),(8728294282281,8732775356944)⟩,⟨(68764729923427,68798641767359),(68807917075445,68841861269749)⟩⟩
private theorem minor300Cell14Weight40Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (536503111/5000000000 : ℝ)≤minorWeight p (20337/20000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (20337/20000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((536503111/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight40Corner2.range
    (RatInterval.point (20337/20000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight40Corner3 : MinorBoxPowers := ⟨⟨(10523908534885,10524611960174),(10523908534885,10524611960174)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(11634263848308,11640936487973),(11634263848308,11640936487973)⟩,⟨(101543387381882,101603591053130),(101609789085735,101670049120837)⟩⟩
private theorem minor300Cell14Weight40Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (536503111/5000000000 : ℝ)≤minorWeight p (20337/20000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (20337/20000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((536503111/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight40Corner3.range
    (RatInterval.point (20337/20000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight40 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (536503111/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight40Corner0Sound p hp) (minor300Cell14Weight40Corner1Sound p hp) (minor300Cell14Weight40Corner2Sound p hp) (minor300Cell14Weight40Corner3Sound p hp)

private def minor300Cell14Weight41Corner0 : MinorBoxPowers := ⟨⟨(6416072885890,6419795949365),(6416072885890,6419795949365)⟩,⟨(6416072885890,6419795949365),(6416072885890,6419795949365)⟩,⟨(10523908534885,10524611960174),(10523908534885,10524611960174)⟩,⟨(7353162231273,7361698366393),(7353162231273,7361698366393)⟩,⟨(41328475529459,41343474038417),(41352600796149,41367614233515)⟩⟩
private theorem minor300Cell14Weight41Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (321290759/2500000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (20337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (20337/20000:ℚ))
  have h0 : (((321290759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (20337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight41Corner1 : MinorBoxPowers := ⟨⟨(6416072885890,6419795949365),(6416072885890,6419795949365)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(10523908534885,10524611960174),(10523908534885,10524611960174)⟩,⟨(9806921232452,9807642778557),(9806921232452,9807642778557)⟩,⟨(68764729923427,68798641767359),(68807917075445,68841861269749)⟩⟩
private theorem minor300Cell14Weight41Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (321290759/2500000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (20337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (20337/20000:ℚ))
  have h0 : (((321290759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (20337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight41Corner2 : MinorBoxPowers := ⟨⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(6416072885890,6419795949365),(6416072885890,6419795949365)⟩,⟨(10523908534885,10524611960174),(10523908534885,10524611960174)⟩,⟨(9806921232452,9807642778557),(9806921232452,9807642778557)⟩,⟨(68764729923427,68798641767359),(68807917075445,68841861269749)⟩⟩
private theorem minor300Cell14Weight41Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (321290759/2500000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (20337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (20337/20000:ℚ))
  have h0 : (((321290759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (20337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight41Corner3 : MinorBoxPowers := ⟨⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(14725408546502,14732869305979),(14725408546502,14732869305979)⟩,⟨(10523908534885,10524611960174),(10523908534885,10524611960174)⟩,⟨(13066258909884,13079502537086),(13066258909884,13079502537086)⟩,⟨(101543387381882,101603591053130),(101609789085735,101670049120837)⟩⟩
private theorem minor300Cell14Weight41Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (321290759/2500000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (20337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (20337/20000:ℚ))
  have h0 : (((321290759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (20337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight41 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (321290759/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight41Corner0Sound p hp) (minor300Cell14Weight41Corner1Sound p hp) (minor300Cell14Weight41Corner2Sound p hp) (minor300Cell14Weight41Corner3Sound p hp)

private theorem minor300Cell14Weight42First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (8683/20000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (8683/20000 : ℝ)
  have h2 : (⟨(8683/20000:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8683/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (780957221501/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(26695551387917/5000000000000:ℚ), (53508290420829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) (right:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26695551387917/5000000000000:ℚ), (5428924764233/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(704762556641/125000000000:ℚ), (5754660250087/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(778355152007/10000000000000:ℚ), (780957221501/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) (right:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(157850424827/500000000000:ℚ), (634137263859/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10642063642397/2000000000000:ℚ), (5438959400433/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10642063642397/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight42Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((8683/20000 : ℝ)^p+(173/100 : ℝ)^p) (8683/20000 : ℝ) := by
  let v0 : ℝ := (8683/20000 : ℝ)
  have h0 : (⟨(8683/20000:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8683/20000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(778355152007/10000000000000:ℚ), (780957221501/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) (right:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(26695551387917/5000000000000:ℚ), (53508290420829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) (right:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54169457927841/10000000000000:ℚ), (5428924764233/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(286014737859/50000000000:ℚ), (5754660250087/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(157850424827/500000000000:ℚ), (634137263859/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10806452250501/2000000000000:ℚ), (5438959400433/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10806452250501/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight42Data : MinorBoxPowers := ⟨⟨(778355152007,780957221501),(778355152007,780957221501)⟩,⟨(778355152007,780957221501),(778355152007,780957221501)⟩,⟨(53391102775834,53508290420829),(53391102775834,53508290420829)⟩,⟨(1705282704608,1716703406472),(1705282704608,1716703406472)⟩,⟨(172890230744767,173016277664992),(173534897103474,173661579297627)⟩⟩

theorem minor300Cell14Weight42 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(49647207/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight42First p hp y hy)
  have boundY : minorWeight p (8683/20000 : ℝ) y (173/100 : ℝ)≤minorWeight p (8683/20000 : ℝ) (8683/20000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (8683/20000 : ℝ) y,minorWeight_swap p (8683/20000 : ℝ) (8683/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(8683/20000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (8683/20000:ℚ)) (RatInterval.point_contains (8683/20000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor300Cell14Weight42Data.range (RatInterval.point (8683/20000:ℚ)) (RatInterval.point (8683/20000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((49647207/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight43First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (8683/20000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (8683/20000 : ℝ)
  have h2 : (⟨(8683/20000:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8683/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(26695551387917/5000000000000:ℚ), (122868094483429/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) (right:=powerIntervalFromScaled (227/100:ℚ) (122465855195997,122868094483429)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26695551387917/5000000000000:ℚ), (122868094483431/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(704762556641/125000000000:ℚ), (130240180152437/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(778355152007/10000000000000:ℚ), (780957221501/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) (right:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(157850424827/500000000000:ℚ), (634137263859/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10642063642397/2000000000000:ℚ), (127083171655897/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10642063642397/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight43Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((8683/20000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (8683/20000 : ℝ)
  have h0 : (⟨(8683/20000:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8683/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(778355152007/10000000000000:ℚ), (780957221501/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) (right:=powerIntervalFromScaled (8683/20000:ℚ) (778355152007,780957221501)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(778355152007/10000000000000:ℚ), (780957221503/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(821943040519/10000000000000:ℚ), (413907327397/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(26695551387917/5000000000000:ℚ), (53508290420829/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) (right:=powerIntervalFromScaled (173/100:ℚ) (53391102775834,53508290420829)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(108277156429391/5000000000000:ℚ), (108621829554283/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-216421716068047/10000000000000:ℚ), (-53931624550997/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-53931624550997/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight43Data : MinorBoxPowers := ⟨⟨(778355152007,780957221501),(778355152007,780957221501)⟩,⟨(53391102775834,53508290420829),(53391102775834,53508290420829)⟩,⟨(0,2),(0,2)⟩,⟨(7382901308504,7391359387861),(7382901308504,7391359387861)⟩,⟨(168813070942648,168935114451383),(169438001084587,169560656599061)⟩⟩

theorem minor300Cell14Weight43 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(437842837/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight43First p hp y hy)
  have boundY : minorWeight p (8683/20000 : ℝ) y (0 : ℝ)≤minorWeight p (8683/20000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (8683/20000 : ℝ) y,minorWeight_swap p (8683/20000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(8683/20000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (8683/20000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight43Data.range (RatInterval.point (8683/20000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((437842837/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight44Corner0 : MinorBoxPowers := ⟨⟨(3554131667840,3558941007628),(3554131667840,3558941007628)⟩,⟨(3554131667840,3558941007628),(3554131667840,3558941007628)⟩,⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(4883638169948,4896863884994),(4883638169948,4896863884994)⟩,⟨(131858226018923,131945216845228),(132241185831279,132328527441116)⟩⟩
private theorem minor300Cell14Weight44Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40844923/1250000000 : ℝ)≤minorWeight p (14263/20000 : ℝ) (14263/20000 : ℝ) (31383/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (14263/20000:ℚ))
    (RatInterval.point_contains (14263/20000:ℚ)) (RatInterval.point_contains (31383/20000:ℚ))
  have h0 : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight44Corner0.range
    (RatInterval.point (14263/20000:ℚ)) (RatInterval.point (14263/20000:ℚ))
    (RatInterval.point (31383/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight44Corner1 : MinorBoxPowers := ⟨⟨(3554131667840,3558941007628),(3554131667840,3558941007628)⟩,⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(11261096683217,11266163990807),(11261096683217,11266163990807)⟩,⟨(343292580299899,343603122412993),(344317900546912,344629632977059)⟩⟩
private theorem minor300Cell14Weight44Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40844923/1250000000 : ℝ)≤minorWeight p (14263/20000 : ℝ) (31383/20000 : ℝ) (31383/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (14263/20000:ℚ))
    (RatInterval.point_contains (31383/20000:ℚ)) (RatInterval.point_contains (31383/20000:ℚ))
  have h0 : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight44Corner1.range
    (RatInterval.point (14263/20000:ℚ)) (RatInterval.point (31383/20000:ℚ))
    (RatInterval.point (31383/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight44Corner2 : MinorBoxPowers := ⟨⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(3554131667840,3558941007628),(3554131667840,3558941007628)⟩,⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(11261096683217,11266163990807),(11261096683217,11266163990807)⟩,⟨(343292580299899,343603122412993),(344317900546912,344629632977059)⟩⟩
private theorem minor300Cell14Weight44Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40844923/1250000000 : ℝ)≤minorWeight p (31383/20000 : ℝ) (14263/20000 : ℝ) (31383/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (31383/20000:ℚ))
    (RatInterval.point_contains (14263/20000:ℚ)) (RatInterval.point_contains (31383/20000:ℚ))
  have h0 : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight44Corner2.range
    (RatInterval.point (31383/20000:ℚ)) (RatInterval.point (14263/20000:ℚ))
    (RatInterval.point (31383/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight44Corner3 : MinorBoxPowers := ⟨⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(39623295497009,39694766456456),(39623295497009,39694766456456)⟩,⟨(25896635374618,25990142318232),(25896635374618,25990142318232)⟩,⟨(628569305830417,629235224991946),(630467029900029,631135446063097)⟩⟩
private theorem minor300Cell14Weight44Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40844923/1250000000 : ℝ)≤minorWeight p (31383/20000 : ℝ) (31383/20000 : ℝ) (31383/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (31383/20000:ℚ))
    (RatInterval.point_contains (31383/20000:ℚ)) (RatInterval.point_contains (31383/20000:ℚ))
  have h0 : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight44Corner3.range
    (RatInterval.point (31383/20000:ℚ)) (RatInterval.point (31383/20000:ℚ))
    (RatInterval.point (31383/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight44 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (40844923/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight44Corner0Sound p hp) (minor300Cell14Weight44Corner1Sound p hp) (minor300Cell14Weight44Corner2Sound p hp) (minor300Cell14Weight44Corner3Sound p hp)

private def minor300Cell14Weight45Corner0 : MinorBoxPowers := ⟨⟨(3130601732171,3135357962683),(3130601732171,3135357962683)⟩,⟨(6081656860050,6085611682830),(6081656860050,6085611682830)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(5629462121561,5641681124749),(5629462121561,5641681124749)⟩,⟨(44893911458596,44911154214368),(44946811395826,44964088009501)⟩⟩
private theorem minor300Cell14Weight45Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40411429/400000000 : ℝ)≤minorWeight p (41051/60000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41051/60000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((40411429/400000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight45Corner0.range
    (RatInterval.point (41051/60000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight45Corner1 : MinorBoxPowers := ⟨⟨(3130601732171,3135357962683),(3130601732171,3135357962683)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(7755727664333,7763169515757),(7755727664333,7763169515757)⟩,⟨(76644557575378,76684482718927),(76727675779564,76767665497220)⟩⟩
private theorem minor300Cell14Weight45Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40411429/400000000 : ℝ)≤minorWeight p (41051/60000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41051/60000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((40411429/400000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight45Corner1.range
    (RatInterval.point (41051/60000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight45Corner2 : MinorBoxPowers := ⟨⟨(11059977226411,11061435789676),(11059977226411,11061435789676)⟩,⟨(6081656860050,6085611682830),(6081656860050,6085611682830)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(8716870516239,8721388828534),(8716870516239,8721388828534)⟩,⟨(71712051177954,71748186484075),(71763725462246,71799900031806)⟩⟩
private theorem minor300Cell14Weight45Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40411429/400000000 : ℝ)≤minorWeight p (62011/60000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (62011/60000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((40411429/400000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight45Corner2.range
    (RatInterval.point (62011/60000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight45Corner3 : MinorBoxPowers := ⟨⟨(11059977226411,11061435789676),(11059977226411,11061435789676)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(12000965384538,12009259916730),(12000965384538,12009259916730)⟩,⟨(109052352943212,109118999198404),(109133708099352,109200424897740)⟩⟩
private theorem minor300Cell14Weight45Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (40411429/400000000 : ℝ)≤minorWeight p (62011/60000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (62011/60000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((40411429/400000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight45Corner3.range
    (RatInterval.point (62011/60000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight45 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (40411429/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight45Corner0Sound p hp) (minor300Cell14Weight45Corner1Sound p hp) (minor300Cell14Weight45Corner2Sound p hp) (minor300Cell14Weight45Corner3Sound p hp)

private def minor300Cell14Weight46Corner0 : MinorBoxPowers := ⟨⟨(6081656860050,6085611682830),(6081656860050,6085611682830)⟩,⟨(6081656860050,6085611682830),(6081656860050,6085611682830)⟩,⟨(11059977226411,11061435789676),(11059977226411,11061435789676)⟩,⟨(7085461172812,7094679336539),(7085461172812,7094679336539)⟩,⟨(40936251769249,40951008082152),(40963878996258,40978652337452)⟩⟩
private theorem minor300Cell14Weight46Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1230182403/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (62011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (62011/60000:ℚ))
  have h0 : (((1230182403/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (62011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight46Corner1 : MinorBoxPowers := ⟨⟨(6081656860050,6085611682830),(6081656860050,6085611682830)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(11059977226411,11061435789676),(11059977226411,11061435789676)⟩,⟨(9761662135012,9762550759537),(9761662135012,9762550759537)⟩,⟨(71712051177954,71748186484075),(71763725462246,71799900031806)⟩⟩
private theorem minor300Cell14Weight46Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1230182403/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (62011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (62011/60000:ℚ))
  have h0 : (((1230182403/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (62011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight46Corner2 : MinorBoxPowers := ⟨⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(6081656860050,6085611682830),(6081656860050,6085611682830)⟩,⟨(11059977226411,11061435789676),(11059977226411,11061435789676)⟩,⟨(9761662135012,9762550759537),(9761662135012,9762550759537)⟩,⟨(71712051177954,71748186484075),(71763725462246,71799900031806)⟩⟩
private theorem minor300Cell14Weight46Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1230182403/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (62011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (62011/60000:ℚ))
  have h0 : (((1230182403/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (62011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight46Corner3 : MinorBoxPowers := ⟨⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(15328250885606,15336822505826),(15328250885606,15336822505826)⟩,⟨(11059977226411,11061435789676),(11059977226411,11061435789676)⟩,⟨(13433644117172,13448672614817),(13433644117172,13448672614817)⟩,⟨(109052352943212,109118999198404),(109133708099352,109200424897740)⟩⟩
private theorem minor300Cell14Weight46Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1230182403/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (62011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (62011/60000:ℚ))
  have h0 : (((1230182403/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (62011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight46 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1230182403/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight46Corner0Sound p hp) (minor300Cell14Weight46Corner1Sound p hp) (minor300Cell14Weight46Corner2Sound p hp) (minor300Cell14Weight46Corner3Sound p hp)

private theorem minor300Cell14Weight47First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (27949/60000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (27949/60000 : ℝ)
  have h2 : (⟨(27949/60000:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27949/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (968423035299/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1012236280949/200000000000:ℚ), (10143870473261/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) (right:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1012236280949/200000000000:ℚ), (12921943850401/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53446075634107/10000000000000:ℚ), (54789041925701/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(965468194357/10000000000000:ℚ), (968423035299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) (right:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3915938996311/10000000000000:ℚ), (1965898761657/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(49514278110793/10000000000000:ℚ), (5087310292939/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (49514278110793/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight47Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27949/60000 : ℝ)^p+(17/10 : ℝ)^p) (27949/60000 : ℝ) := by
  let v0 : ℝ := (27949/60000 : ℝ)
  have h0 : (⟨(27949/60000:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27949/60000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(965468194357/10000000000000:ℚ), (968423035299/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) (right:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1012236280949/200000000000:ℚ), (10143870473261/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) (right:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51577282241807/10000000000000:ℚ), (12921943850401/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13616402511837/2500000000000:ℚ), (54789041925701/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3915938996311/10000000000000:ℚ), (1965898761657/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(25266906262017/5000000000000:ℚ), (5087310292939/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (25266906262017/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight47Data : MinorBoxPowers := ⟨⟨(965468194357,968423035299),(965468194357,968423035299)⟩,⟨(965468194357,968423035299),(965468194357,968423035299)⟩,⟨(50611814047450,50719352366305),(50611814047450,50719352366305)⟩,⟨(1979775061893,1991911913952),(1979775061893,1991911913952)⟩,⟨(160418964835541,160532846137224),(160998783903919,161113225457391)⟩⟩

theorem minor300Cell14Weight47 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(62084677/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight47First p hp y hy)
  have boundY : minorWeight p (27949/60000 : ℝ) y (17/10 : ℝ)≤minorWeight p (27949/60000 : ℝ) (27949/60000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (27949/60000 : ℝ) y,minorWeight_swap p (27949/60000 : ℝ) (27949/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27949/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (27949/60000:ℚ)) (RatInterval.point_contains (27949/60000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor300Cell14Weight47Data.range (RatInterval.point (27949/60000:ℚ)) (RatInterval.point (27949/60000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((62084677/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell14CertifiedGain6 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((7/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 6 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 6 r j:ℝ)≤g := by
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
    have hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(44051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((368752303/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((368752303/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(44051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((368752303/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((368752303/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1721144089/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1405207083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1721144089/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1405207083/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(44051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((368752303/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((368752303/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1721144089/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1405207083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1721144089/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1405207083/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(44051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((368752303/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((368752303/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2133351/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(7633149/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((182382173/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(10196329/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((182382173/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(10196329/312500000 : ℝ) :=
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
    have hz : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1721144089/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1405207083/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1721144089/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1405207083/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(44051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((368752303/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((368752303/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(44051/60000:ℚ), (59011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(44051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((368752303/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((368752303/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1204253267/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((182382173/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(10196329/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2133351/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(7633149/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((182382173/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(10196329/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((182382173/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(10196329/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((182382173/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(10196329/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (22249/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((2133351/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(7633149/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(48389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((452527827/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(452527827/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(48389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((452527827/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(452527827/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(48389/60000:ℚ), (88549/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(48389/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((452527827/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((452527827/10000000000:ℚ):ℚ):ℝ)≤(452527827/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain7 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((2/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 7 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 7 r j:ℝ)≤g := by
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
    have hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(43051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278706061/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278706061/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(43051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278706061/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278706061/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((822742139/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(671717777/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((822742139/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(671717777/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(43051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278706061/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278706061/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((822742139/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(671717777/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((822742139/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(671717777/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(43051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278706061/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278706061/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((17532649/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(78414969/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((423941831/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(379216921/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((423941831/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(379216921/10000000000 : ℝ) :=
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
    have hz : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((822742139/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(671717777/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((822742139/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(671717777/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(43051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278706061/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278706061/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(43051/60000:ℚ), (60011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(43051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278706061/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278706061/2000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(142216351/1250000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((423941831/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(379216921/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((17532649/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(78414969/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((423941831/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(379216921/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((423941831/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(379216921/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((423941831/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(379216921/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (24149/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((17532649/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(78414969/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(45589/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((385771869/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(385771869/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(45589/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((385771869/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(385771869/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(45589/60000:ℚ), (91349/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(45589/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((385771869/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((385771869/10000000000:ℚ):ℚ):ℝ)≤(385771869/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain8 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((3/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 8 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 8 r j:ℝ)≤g := by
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
    have hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((393527543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(321290759/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((393527543/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(321290759/2500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((393527543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(321290759/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((393527543/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(321290759/2500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22201043/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(49647207/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((244741049/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(437842837/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((244741049/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(437842837/10000000000 : ℝ) :=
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
    have hz : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((393527543/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(321290759/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((393527543/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(321290759/2500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(14017/20000:ℚ), (20337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1314253493/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(536503111/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((244741049/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(437842837/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22201043/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(49647207/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((244741049/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(437842837/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((244741049/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(437842837/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((244741049/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(437842837/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (8683/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22201043/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(49647207/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14263/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((40844923/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(40844923/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14263/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((40844923/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(40844923/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(14263/20000:ℚ), (31383/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(14263/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((40844923/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((40844923/1250000000:ℚ):ℚ):ℝ)≤(40844923/1250000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell14Weight48First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27949/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27949/60000 : ℝ)
  have h2 : (⟨(27949/60000:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27949/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1012236280949/200000000000:ℚ), (799405617121/62500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) (right:=powerIntervalFromScaled (23/10:ℚ) (127479475183076,127904898739360)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1012236280949/200000000000:ℚ), (63952449369681/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53446075634107/10000000000000:ℚ), (33894798165931/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(965468194357/10000000000000:ℚ), (968423035299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) (right:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3915938996311/10000000000000:ℚ), (1965898761657/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(49514278110793/10000000000000:ℚ), (131663253667413/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (49514278110793/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight48Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27949/60000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (27949/60000 : ℝ)
  have h0 : (⟨(27949/60000:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27949/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(965468194357/10000000000000:ℚ), (968423035299/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) (right:=powerIntervalFromScaled (27949/60000:ℚ) (965468194357,968423035299)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(965468194357/10000000000000:ℚ), (968423035301/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(25488360331/250000000000:ℚ), (51326420871/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1012236280949/200000000000:ℚ), (10143870473261/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) (right:=powerIntervalFromScaled (17/10:ℚ) (50611814047450,50719352366305)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(205281517776457/10000000000000:ℚ), (205920570607199/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-204901036193959/10000000000000:ℚ), (-204254989359037/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-204254989359037/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight48Data : MinorBoxPowers := ⟨⟨(965468194357,968423035299),(965468194357,968423035299)⟩,⟨(50611814047450,50719352366305),(50611814047450,50719352366305)⟩,⟨(0,2),(0,2)⟩,⟨(7808790678786,7816082334323),(7808790678786,7816082334323)⟩,⟨(155518692881072,155627860900086),(156076404657391,156186107136427)⟩⟩

theorem minor300Cell14Weight48 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(100516307/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight48First p hp y hy)
  have boundY : minorWeight p (27949/60000 : ℝ) y (0 : ℝ)≤minorWeight p (27949/60000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27949/60000 : ℝ) y,minorWeight_swap p (27949/60000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(27949/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (27949/60000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight48Data.range (RatInterval.point (27949/60000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((100516307/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight49Corner0 : MinorBoxPowers := ⟨⟨(2889317301765,2894010357154),(2889317301765,2894010357154)⟩,⟨(2889317301765,2894010357154),(2889317301765,2894010357154)⟩,⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(4230905276964,4244660774516),(4230905276964,4244660774516)⟩,⟨(143296766734745,143394354252854),(143749198519462,143847210103994)⟩⟩
private theorem minor300Cell14Weight49Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (275111993/10000000000 : ℝ)≤minorWeight p (39989/60000 : ℝ) (39989/60000 : ℝ) (96949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39989/60000:ℚ))
    (RatInterval.point_contains (39989/60000:ℚ)) (RatInterval.point_contains (96949/60000:ℚ))
  have h0 : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight49Corner0.range
    (RatInterval.point (39989/60000:ℚ)) (RatInterval.point (39989/60000:ℚ))
    (RatInterval.point (96949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight49Corner1 : MinorBoxPowers := ⟨⟨(2889317301765,2894010357154),(2889317301765,2894010357154)⟩,⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(10813929504008,10817135243309),(10813929504008,10817135243309)⟩,⟨(391452404420256,391819664957760),(392704964363856,393073721157857)⟩⟩
private theorem minor300Cell14Weight49Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (275111993/10000000000 : ℝ)≤minorWeight p (39989/60000 : ℝ) (96949/60000 : ℝ) (96949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39989/60000:ℚ))
    (RatInterval.point_contains (96949/60000:ℚ)) (RatInterval.point_contains (96949/60000:ℚ))
  have h0 : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight49Corner1.range
    (RatInterval.point (39989/60000:ℚ)) (RatInterval.point (96949/60000:ℚ))
    (RatInterval.point (96949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight49Corner2 : MinorBoxPowers := ⟨⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(2889317301765,2894010357154),(2889317301765,2894010357154)⟩,⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(10813929504008,10817135243309),(10813929504008,10817135243309)⟩,⟨(391452404420256,391819664957760),(392704964363856,393073721157857)⟩⟩
private theorem minor300Cell14Weight49Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (275111993/10000000000 : ℝ)≤minorWeight p (96949/60000 : ℝ) (39989/60000 : ℝ) (96949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (96949/60000:ℚ))
    (RatInterval.point_contains (39989/60000:ℚ)) (RatInterval.point_contains (96949/60000:ℚ))
  have h0 : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight49Corner2.range
    (RatInterval.point (96949/60000:ℚ)) (RatInterval.point (39989/60000:ℚ))
    (RatInterval.point (96949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight49Corner3 : MinorBoxPowers := ⟨⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(43335739003783,43418995849762),(43335739003783,43418995849762)⟩,⟨(27550157133833,27656117831111),(27550157133833,27656117831111)⟩,⟨(730157877278598,730959423282103),(732505933760070,733310659437793)⟩⟩
private theorem minor300Cell14Weight49Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (275111993/10000000000 : ℝ)≤minorWeight p (96949/60000 : ℝ) (96949/60000 : ℝ) (96949/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (96949/60000:ℚ))
    (RatInterval.point_contains (96949/60000:ℚ)) (RatInterval.point_contains (96949/60000:ℚ))
  have h0 : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight49Corner3.range
    (RatInterval.point (96949/60000:ℚ)) (RatInterval.point (96949/60000:ℚ))
    (RatInterval.point (96949/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight49 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (275111993/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight49Corner0Sound p hp) (minor300Cell14Weight49Corner1Sound p hp) (minor300Cell14Weight49Corner2Sound p hp) (minor300Cell14Weight49Corner3Sound p hp)

private def minor300Cell14Weight50Corner0 : MinorBoxPowers := ⟨⟨(2903047005890,2907744343075),(2903047005890,2907744343075)⟩,⟨(5759179504075,5763335065457),(5759179504075,5763335065457)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(5381675463698,5394272853495),(5381675463698,5394272853495)⟩,⟨(45105860580006,45123239086879),(45162895295370,45180310375920)⟩⟩
private theorem minor300Cell14Weight50Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (474865131/5000000000 : ℝ)≤minorWeight p (40051/60000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (40051/60000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((474865131/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight50Corner0.range
    (RatInterval.point (40051/60000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight50Corner1 : MinorBoxPowers := ⟨⟨(2903047005890,2907744343075),(2903047005890,2907744343075)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(7660115559906,7667824588364),(7660115559906,7667824588364)⟩,⟨(80519020616515,80561979922213),(80612663054261,80655696293014)⟩⟩
private theorem minor300Cell14Weight50Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (474865131/5000000000 : ℝ)≤minorWeight p (40051/60000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (40051/60000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((474865131/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight50Corner1.range
    (RatInterval.point (40051/60000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight50Corner2 : MinorBoxPowers := ⟨⟨(11614117400362,11616392352660),(11614117400362,11616392352660)⟩,⟨(5759179504075,5763335065457),(5759179504075,5763335065457)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(8700189115548,8704761702423),(8700189115548,8704761702423)⟩,⟨(74883249816806,74921812072788),(74944068523321,74982677665091)⟩⟩
private theorem minor300Cell14Weight50Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (474865131/5000000000 : ℝ)≤minorWeight p (63011/60000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (63011/60000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((474865131/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight50Corner2.range
    (RatInterval.point (63011/60000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight50Corner3 : MinorBoxPowers := ⟨⟨(11614117400362,11616392352660),(11614117400362,11616392352660)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(12373602083259,12383588432207),(12373602083259,12383588432207)⟩,⟨(117003894802747,117077507547656),(117101819087184,117175518507401)⟩⟩
private theorem minor300Cell14Weight50Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (474865131/5000000000 : ℝ)≤minorWeight p (63011/60000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (63011/60000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((474865131/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight50Corner3.range
    (RatInterval.point (63011/60000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight50 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (474865131/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight50Corner0Sound p hp) (minor300Cell14Weight50Corner1Sound p hp) (minor300Cell14Weight50Corner2Sound p hp) (minor300Cell14Weight50Corner3Sound p hp)

private def minor300Cell14Weight51Corner0 : MinorBoxPowers := ⟨⟨(5759179504075,5763335065457),(5759179504075,5763335065457)⟩,⟨(5759179504075,5763335065457),(5759179504075,5763335065457)⟩,⟨(11614117400362,11616392352660),(11614117400362,11616392352660)⟩,⟨(6822999320444,6832849203301),(6822999320444,6832849203301)⟩,⟨(40668824754843,40683416483764),(40699961901037,40714572769764)⟩⟩
private theorem minor300Cell14Weight51Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1178266337/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (63011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (63011/60000:ℚ))
  have h0 : (((1178266337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (63011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight51Corner1 : MinorBoxPowers := ⟨⟨(5759179504075,5763335065457),(5759179504075,5763335065457)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(11614117400362,11616392352660),(11614117400362,11616392352660)⟩,⟨(9711652739433,9712725060934),(9711652739433,9712725060934)⟩,⟨(74883249816806,74921812072788),(74944068523321,74982677665091)⟩⟩
private theorem minor300Cell14Weight51Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1178266337/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (63011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (63011/60000:ℚ))
  have h0 : (((1178266337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (63011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight51Corner2 : MinorBoxPowers := ⟨⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(5759179504075,5763335065457),(5759179504075,5763335065457)⟩,⟨(11614117400362,11616392352660),(11614117400362,11616392352660)⟩,⟨(9711652739433,9712725060934),(9711652739433,9712725060934)⟩,⟨(74883249816806,74921812072788),(74944068523321,74982677665091)⟩⟩
private theorem minor300Cell14Weight51Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1178266337/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (63011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (63011/60000:ℚ))
  have h0 : (((1178266337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (63011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight51Corner3 : MinorBoxPowers := ⟨⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(15947478595056,15957223636367),(15947478595056,15957223636367)⟩,⟨(11614117400362,11616392352660),(11614117400362,11616392352660)⟩,⟨(13806396907413,13823275439695),(13806396907413,13823275439695)⟩,⟨(117003894802747,117077507547656),(117101819087184,117175518507401)⟩⟩
private theorem minor300Cell14Weight51Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1178266337/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (63011/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (63011/60000:ℚ))
  have h0 : (((1178266337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (63011/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight51 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1178266337/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight51Corner0Sound p hp) (minor300Cell14Weight51Corner1Sound p hp) (minor300Cell14Weight51Corner2Sound p hp) (minor300Cell14Weight51Corner3Sound p hp)

private theorem minor300Cell14Weight52First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (29849/60000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (29849/60000 : ℝ)
  have h2 : (⟨(29849/60000:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29849/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (118400954859/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(47931556896579/10000000000000:ℚ), (9605995909661/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) (right:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47931556896579/10000000000000:ℚ), (9842797819379/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50615724082787/10000000000000:ℚ), (52166828442709/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(590353745953/5000000000000:ℚ), (118400954859/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) (right:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(478894958717/1000000000000:ℚ), (1201769691819/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(45808645315511/10000000000000:ℚ), (47377878855539/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (45808645315511/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight52Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((29849/60000 : ℝ)^p+(167/100 : ℝ)^p) (29849/60000 : ℝ) := by
  let v0 : ℝ := (29849/60000 : ℝ)
  have h0 : (⟨(29849/60000:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29849/60000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(590353745953/5000000000000:ℚ), (118400954859/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) (right:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(47931556896579/10000000000000:ℚ), (9605995909661/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) (right:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9822452877697/2000000000000:ℚ), (9842797819379/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81035236241/15625000000:ℚ), (52166828442709/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(478894958717/1000000000000:ℚ), (1201769691819/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(11763868106741/2500000000000:ℚ), (47377878855539/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (11763868106741/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight52Data : MinorBoxPowers := ⟨⟨(1180707491906,1184009548590),(1180707491906,1184009548590)⟩,⟨(1180707491906,1184009548590),(1180707491906,1184009548590)⟩,⟨(47931556896579,48029979548305),(47931556896579,48029979548305)⟩,⟨(2275990764719,2288738985097),(2275990764719,2288738985097)⟩,⟨(149095240878090,149198290622956),(149616434234903,149719977810902)⟩⟩

theorem minor300Cell14Weight52 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(153508521/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight52First p hp y hy)
  have boundY : minorWeight p (29849/60000 : ℝ) y (167/100 : ℝ)≤minorWeight p (29849/60000 : ℝ) (29849/60000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (29849/60000 : ℝ) y,minorWeight_swap p (29849/60000 : ℝ) (29849/60000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(29849/60000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (29849/60000:ℚ)) (RatInterval.point_contains (29849/60000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor300Cell14Weight52Data.range (RatInterval.point (29849/60000:ℚ)) (RatInterval.point (29849/60000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((153508521/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight53First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (29849/60000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (29849/60000 : ℝ)
  have h2 : (⟨(29849/60000:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29849/60000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(47931556896579/10000000000000:ℚ), (13307887423197/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) (right:=powerIntervalFromScaled (233/100:ℚ) (132629366322556,133078874231970)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47931556896579/10000000000000:ℚ), (33269718557993/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50615724082787/10000000000000:ℚ), (141063606685891/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(590353745953/5000000000000:ℚ), (118400954859/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) (right:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(478894958717/1000000000000:ℚ), (1201769691819/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(45808645315511/10000000000000:ℚ), (136274657098721/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (45808645315511/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight53Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((29849/60000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (29849/60000 : ℝ)
  have h0 : (⟨(29849/60000:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29849/60000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(590353745953/5000000000000:ℚ), (118400954859/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) (right:=powerIntervalFromScaled (29849/60000:ℚ) (1180707491906,1184009548590)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(590353745953/5000000000000:ℚ), (74000596787/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(311706777863/2500000000000:ℚ), (313762530377/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(47931556896579/10000000000000:ℚ), (9605995909661/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) (right:=powerIntervalFromScaled (167/100:ℚ) (47931556896579,48029979548305)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(48602598693131/2500000000000:ℚ), (195001716966119/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-193754889854667/10000000000000:ℚ), (-24144418081377/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-24144418081377/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight53Data : MinorBoxPowers := ⟨⟨(1180707491906,1184009548590),(1180707491906,1184009548590)⟩,⟨(47931556896579,48029979548305),(47931556896579,48029979548305)⟩,⟨(0,2),(0,2)⟩,⟨(8216080904771,8222175210329),(8216080904771,8222175210329)⟩,⟨(143286472818212,143384050692035),(143783272836539,143881316373859)⟩⟩

theorem minor300Cell14Weight53 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(114765547/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight53First p hp y hy)
  have boundY : minorWeight p (29849/60000 : ℝ) y (0 : ℝ)≤minorWeight p (29849/60000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (29849/60000 : ℝ) y,minorWeight_swap p (29849/60000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(29849/60000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (29849/60000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight53Data.range (RatInterval.point (29849/60000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((114765547/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight54Corner0 : MinorBoxPowers := ⟨⟨(2313798553827,2318229843065),(2313798553827,2318229843065)⟩,⟨(2313798553827,2318229843065),(2313798553827,2318229843065)⟩,⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(3627422063258,3641329538985),(3627422063258,3641329538985)⟩,⟨(157164537500776,157275284213757),(157697170368215,157808428929670)⟩⟩
private theorem minor300Cell14Weight54Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (229862377/10000000000 : ℝ)≤minorWeight p (37189/60000 : ℝ) (37189/60000 : ℝ) (99749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37189/60000:ℚ))
    (RatInterval.point_contains (37189/60000:ℚ)) (RatInterval.point_contains (99749/60000:ℚ))
  have h0 : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight54Corner0.range
    (RatInterval.point (37189/60000:ℚ)) (RatInterval.point (37189/60000:ℚ))
    (RatInterval.point (99749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight54Corner1 : MinorBoxPowers := ⟨⟨(2313798553827,2318229843065),(2313798553827,2318229843065)⟩,⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(10321663610449,10322901496761),(10321663610449,10322901496761)⟩,⟨(446303911543302,446737613878639),(447822305262256,448257872425142)⟩⟩
private theorem minor300Cell14Weight54Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (229862377/10000000000 : ℝ)≤minorWeight p (37189/60000 : ℝ) (99749/60000 : ℝ) (99749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37189/60000:ℚ))
    (RatInterval.point_contains (99749/60000:ℚ)) (RatInterval.point_contains (99749/60000:ℚ))
  have h0 : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight54Corner1.range
    (RatInterval.point (37189/60000:ℚ)) (RatInterval.point (99749/60000:ℚ))
    (RatInterval.point (99749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight54Corner2 : MinorBoxPowers := ⟨⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(2313798553827,2318229843065),(2313798553827,2318229843065)⟩,⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(10321663610449,10322901496761),(10321663610449,10322901496761)⟩,⟨(446303911543302,446737613878639),(447822305262256,448257872425142)⟩⟩
private theorem minor300Cell14Weight54Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (229862377/10000000000 : ℝ)≤minorWeight p (99749/60000 : ℝ) (37189/60000 : ℝ) (99749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (99749/60000:ℚ))
    (RatInterval.point_contains (37189/60000:ℚ)) (RatInterval.point_contains (99749/60000:ℚ))
  have h0 : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight54Corner2.range
    (RatInterval.point (99749/60000:ℚ)) (RatInterval.point (37189/60000:ℚ))
    (RatInterval.point (99749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight54Corner3 : MinorBoxPowers := ⟨⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(47275301709386,47371521997416),(47275301709386,47371521997416)⟩,⟨(29257648489851,29376866946674),(29257648489851,29376866946674)⟩,⟨(844554660143942,845513255537044),(847432023945964,848394623094588)⟩⟩
private theorem minor300Cell14Weight54Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (229862377/10000000000 : ℝ)≤minorWeight p (99749/60000 : ℝ) (99749/60000 : ℝ) (99749/60000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (99749/60000:ℚ))
    (RatInterval.point_contains (99749/60000:ℚ)) (RatInterval.point_contains (99749/60000:ℚ))
  have h0 : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight54Corner3.range
    (RatInterval.point (99749/60000:ℚ)) (RatInterval.point (99749/60000:ℚ))
    (RatInterval.point (99749/60000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight54 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (229862377/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight54Corner0Sound p hp) (minor300Cell14Weight54Corner1Sound p hp) (minor300Cell14Weight54Corner2Sound p hp) (minor300Cell14Weight54Corner3Sound p hp)

private def minor300Cell14Weight55Corner0 : MinorBoxPowers := ⟨⟨(2686900487365,2691520292358),(2686900487365,2691520292358)⟩,⟨(5448417614203,5452744305611),(5448417614203,5452744305611)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(5139637004048,5152562497514),(5139637004048,5152562497514)⟩,⟨(45440332132573,45457925382744),(45501632505147,45519265180903)⟩⟩
private theorem minor300Cell14Weight55Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (222864919/2500000000 : ℝ)≤minorWeight p (13017/20000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (13017/20000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((222864919/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight55Corner0.range
    (RatInterval.point (13017/20000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight55Corner1 : MinorBoxPowers := ⟨⟨(2686900487365,2691520292358),(2686900487365,2691520292358)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(7559354137741,7567339870906),(7559354137741,7567339870906)⟩,⟨(84646142408275,84692386183439),(84751160132237,84797488165971)⟩⟩
private theorem minor300Cell14Weight55Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (222864919/2500000000 : ℝ)≤minorWeight p (13017/20000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (13017/20000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((222864919/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight55Corner1.range
    (RatInterval.point (13017/20000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight55Corner2 : MinorBoxPowers := ⟨⟨(12186636937805,12189791753784),(12186636937805,12189791753784)⟩,⟨(5448417614203,5452744305611),(5448417614203,5452744305611)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(8678251794272,8682895573215),(8678251794272,8682895573215)⟩,⟨(78288072959190,78329279190995),(78358750983125,78400012506432)⟩⟩
private theorem minor300Cell14Weight55Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (222864919/2500000000 : ℝ)≤minorWeight p (21337/20000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (21337/20000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((222864919/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight55Corner2.range
    (RatInterval.point (21337/20000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight55Corner3 : MinorBoxPowers := ⟨⟨(12186636937805,12189791753784),(12186636937805,12189791753784)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(12752183384053,12763932269485),(12752183384053,12763932269485)⟩,⟨(125417576186129,125498710828661),(125533799498179,125615039079905)⟩⟩
private theorem minor300Cell14Weight55Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (222864919/2500000000 : ℝ)≤minorWeight p (21337/20000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (21337/20000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((222864919/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight55Corner3.range
    (RatInterval.point (21337/20000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight55 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (222864919/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight55Corner0Sound p hp) (minor300Cell14Weight55Corner1Sound p hp) (minor300Cell14Weight55Corner2Sound p hp) (minor300Cell14Weight55Corner3Sound p hp)

private def minor300Cell14Weight56Corner0 : MinorBoxPowers := ⟨⟨(5448417614203,5452744305611),(5448417614203,5452744305611)⟩,⟨(5448417614203,5452744305611),(5448417614203,5452744305611)⟩,⟨(12186636937805,12189791753784),(12186636937805,12189791753784)⟩,⟨(6565765491749,6576197629233),(6565765491749,6576197629233)⟩,⟨(40524811984747,40539315269355),(40559494912102,40574019485005)⟩⟩
private theorem minor300Cell14Weight56Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1129205959/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (21337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (21337/20000:ℚ))
  have h0 : (((1129205959/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (21337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight56Corner1 : MinorBoxPowers := ⟨⟨(5448417614203,5452744305611),(5448417614203,5452744305611)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(12186636937805,12189791753784),(12186636937805,12189791753784)⟩,⟨(9656897266948,9658169608359),(9656897266948,9658169608359)⟩,⟨(78288072959190,78329279190995),(78358750983125,78400012506432)⟩⟩
private theorem minor300Cell14Weight56Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1129205959/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (21337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (21337/20000:ℚ))
  have h0 : (((1129205959/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (21337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight56Corner2 : MinorBoxPowers := ⟨⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(5448417614203,5452744305611),(5448417614203,5452744305611)⟩,⟨(12186636937805,12189791753784),(12186636937805,12189791753784)⟩,⟨(9656897266948,9658169608359),(9656897266948,9658169608359)⟩,⟨(78288072959190,78329279190995),(78358750983125,78400012506432)⟩⟩
private theorem minor300Cell14Weight56Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1129205959/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (21337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (21337/20000:ℚ))
  have h0 : (((1129205959/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (21337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight56Corner3 : MinorBoxPowers := ⟨⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(16583317447253,16594300196363),(16583317447253,16594300196363)⟩,⟨(12186636937805,12189791753784),(12186636937805,12189791753784)⟩,⟨(14184525077097,14203319466951),(14184525077097,14203319466951)⟩,⟨(125417576186129,125498710828661),(125533799498179,125615039079905)⟩⟩
private theorem minor300Cell14Weight56Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (1129205959/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (21337/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (21337/20000:ℚ))
  have h0 : (((1129205959/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (21337/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight56 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1129205959/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight56Corner0Sound p hp) (minor300Cell14Weight56Corner1Sound p hp) (minor300Cell14Weight56Corner2Sound p hp) (minor300Cell14Weight56Corner3Sound p hp)

private theorem minor300Cell14Weight57First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (10583/20000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (10583/20000 : ℝ)
  have h2 : (⟨(10583/20000:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10583/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (178717395707/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(45348486763047/10000000000000:ℚ), (22719155254289/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) (right:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(45348486763047/10000000000000:ℚ), (23434024837117/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(47888002021777/10000000000000:ℚ), (49680132654689/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1426103774747/10000000000000:ℚ), (178717395707/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) (right:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5784276910373/10000000000000:ℚ), (1451185253141/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(42083261009213/10000000000000:ℚ), (10973963936079/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (42083261009213/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight57Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((10583/20000 : ℝ)^p+(41/25 : ℝ)^p) (10583/20000 : ℝ) := by
  let v0 : ℝ := (10583/20000 : ℝ)
  have h0 : (⟨(10583/20000:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10583/20000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1426103774747/10000000000000:ℚ), (178717395707/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) (right:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(45348486763047/10000000000000:ℚ), (22719155254289/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) (right:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23387295268897/5000000000000:ℚ), (23434024837117/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4939396760791/1000000000000:ℚ), (49680132654689/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5784276910373/10000000000000:ℚ), (1451185253141/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(21794613297673/5000000000000:ℚ), (10973963936079/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (21794613297673/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell14Weight57Data : MinorBoxPowers := ⟨⟨(1426103774747,1429739165656),(1426103774747,1429739165656)⟩,⟨(1426103774747,1429739165656),(1426103774747,1429739165656)⟩,⟨(45348486763047,45438310508578),(45348486763047,45438310508578)⟩,⟨(2594102050490,2607344558186),(2594102050490,2607344558186)⟩,⟨(138865507182673,138958960769165),(139333746045925,139427634763159)⟩⟩

theorem minor300Cell14Weight57 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(93880209/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight57First p hp y hy)
  have boundY : minorWeight p (10583/20000 : ℝ) y (41/25 : ℝ)≤minorWeight p (10583/20000 : ℝ) (10583/20000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (10583/20000 : ℝ) y,minorWeight_swap p (10583/20000 : ℝ) (10583/20000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(10583/20000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell14Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (10583/20000:ℚ)) (RatInterval.point_contains (10583/20000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor300Cell14Weight57Data.range (RatInterval.point (10583/20000:ℚ)) (RatInterval.point (10583/20000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((93880209/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell14Weight58First (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (10583/20000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (10583/20000 : ℝ)
  have h2 : (⟨(10583/20000:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10583/20000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(45348486763047/10000000000000:ℚ), (13839191823861/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) (right:=powerIntervalFromScaled (59/25:ℚ) (137917406281189,138391918238610)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(45348486763047/10000000000000:ℚ), (34597979559653/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(47888002021777/10000000000000:ℚ), (146695433332929/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1426103774747/10000000000000:ℚ), (178717395707/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) (right:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5784276910373/10000000000000:ℚ), (1451185253141/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(42083261009213/10000000000000:ℚ), (35227789105639/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (42083261009213/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell14Weight58Second (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((10583/20000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (10583/20000 : ℝ)
  have h0 : (⟨(10583/20000:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10583/20000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(132/125:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(507/125:ℚ), (203/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1426103774747/10000000000000:ℚ), (178717395707/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) (right:=powerIntervalFromScaled (10583/20000:ℚ) (1426103774747,1429739165656)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1426103774747/10000000000000:ℚ), (714869582829/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(376491396533/2500000000000:ℚ), (757761757799/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(45348486763047/10000000000000:ℚ), (22719155254289/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) (right:=powerIntervalFromScaled (41/25:ℚ) (45348486763047,45438310508578)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(91966731155459/5000000000000:ℚ), (184479540664827/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-36594715015739/2000000000000:ℚ), (-4560448469883/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-4560448469883/250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell14Weight58Data : MinorBoxPowers := ⟨⟨(1426103774747,1429739165656),(1426103774747,1429739165656)⟩,⟨(45348486763047,45438310508578),(45348486763047,45438310508578)⟩,⟨(0,2),(0,2)⟩,⟨(8604546926217,8609428365073),(8604546926217,8609428365073)⟩,⟨(132061395046182,132148571935855),(132503084352733,132590666019865)⟩⟩

theorem minor300Cell14Weight58 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(325963101/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell14Weight58First p hp y hy)
  have boundY : minorWeight p (10583/20000 : ℝ) y (0 : ℝ)≤minorWeight p (10583/20000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (10583/20000 : ℝ) y,minorWeight_swap p (10583/20000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(10583/20000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell14Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell14Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (10583/20000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell14Weight58Data.range (RatInterval.point (10583/20000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((325963101/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell14Weight59Corner0 : MinorBoxPowers := ⟨⟨(1820962440440,1825021204757),(1820962440440,1825021204757)⟩,⟨(1820962440440,1825021204757),(1820962440440,1825021204757)⟩,⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(3072761049837,3086474140983),(3072761049837,3086474140983)⟩,⟨(173643686439090,173770475898091),(174269149764017,174396556259745)⟩⟩
private theorem minor300Cell14Weight59Corner0Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (88096953/5000000000 : ℝ)≤minorWeight p (11463/20000 : ℝ) (11463/20000 : ℝ) (34183/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11463/20000:ℚ))
    (RatInterval.point_contains (11463/20000:ℚ)) (RatInterval.point_contains (34183/20000:ℚ))
  have h0 : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight59Corner0.range
    (RatInterval.point (11463/20000:ℚ)) (RatInterval.point (11463/20000:ℚ))
    (RatInterval.point (34183/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight59Corner1 : MinorBoxPowers := ⟨⟨(1820962440440,1825021204757),(1820962440440,1825021204757)⟩,⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(9783886020636,9784692701854),(9783886020636,9784692701854)⟩,⟨(508477303070609,508988397690366),(510305405821135,510818806727960)⟩⟩
private theorem minor300Cell14Weight59Corner1Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (88096953/5000000000 : ℝ)≤minorWeight p (11463/20000 : ℝ) (34183/20000 : ℝ) (34183/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11463/20000:ℚ))
    (RatInterval.point_contains (34183/20000:ℚ)) (RatInterval.point_contains (34183/20000:ℚ))
  have h0 : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight59Corner1.range
    (RatInterval.point (11463/20000:ℚ)) (RatInterval.point (34183/20000:ℚ))
    (RatInterval.point (34183/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight59Corner2 : MinorBoxPowers := ⟨⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(1820962440440,1825021204757),(1820962440440,1825021204757)⟩,⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(9783886020636,9784692701854),(9783886020636,9784692701854)⟩,⟨(508477303070609,508988397690366),(510305405821135,510818806727960)⟩⟩
private theorem minor300Cell14Weight59Corner2Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (88096953/5000000000 : ℝ)≤minorWeight p (34183/20000 : ℝ) (11463/20000 : ℝ) (34183/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (34183/20000:ℚ))
    (RatInterval.point_contains (11463/20000:ℚ)) (RatInterval.point_contains (34183/20000:ℚ))
  have h0 : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight59Corner2.range
    (RatInterval.point (34183/20000:ℚ)) (RatInterval.point (11463/20000:ℚ))
    (RatInterval.point (34183/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell14Weight59Corner3 : MinorBoxPowers := ⟨⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(51448915908914,51559339928020),(51448915908914,51559339928020)⟩,⟨(31019281839576,31152577148764),(31019281839576,31152577148764)⟩,⟨(972945964844731,974085537719018),(976441606495882,977586170199704)⟩⟩
private theorem minor300Cell14Weight59Corner3Sound (p : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) :
    (88096953/5000000000 : ℝ)≤minorWeight p (34183/20000 : ℝ) (34183/20000 : ℝ) (34183/20000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell14Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (34183/20000:ℚ))
    (RatInterval.point_contains (34183/20000:ℚ)) (RatInterval.point_contains (34183/20000:ℚ))
  have h0 : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell14Weight59Corner3.range
    (RatInterval.point (34183/20000:ℚ)) (RatInterval.point (34183/20000:ℚ))
    (RatInterval.point (34183/20000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell14Weight59 (p x y z : ℝ) (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (88096953/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell14Weight59Corner0Sound p hp) (minor300Cell14Weight59Corner1Sound p hp) (minor300Cell14Weight59Corner2Sound p hp) (minor300Cell14Weight59Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell14CertifiedGain9 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 9 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 9 r j:ℝ)≤g := by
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
    have hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((618715677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((618715677/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((618715677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((618715677/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((60270723/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1230182403/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((60270723/400000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1230182403/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((618715677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((618715677/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((60270723/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1230182403/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((60270723/400000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1230182403/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((618715677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((618715677/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((13881391/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(62084677/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((561856089/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(100516307/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((561856089/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(100516307/2000000000 : ℝ) :=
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
    have hz : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((60270723/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1230182403/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((60270723/400000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1230182403/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((618715677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((618715677/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(41051/60000:ℚ), (62011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((618715677/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((618715677/5000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(40411429/400000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((561856089/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(100516307/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((13881391/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(62084677/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((561856089/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(100516307/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((561856089/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(100516307/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((561856089/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(100516307/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (27949/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((13881391/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(62084677/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(39989/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((275111993/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(275111993/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(39989/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((275111993/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(275111993/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(39989/60000:ℚ), (96949/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(39989/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((275111993/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((275111993/10000000000:ℚ):ℚ):ℝ)≤(275111993/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain10 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((11/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 10 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 10 r j:ℝ)≤g := by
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
    have hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(40051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(40051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1443179561/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1178266337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1443179561/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1178266337/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(40051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1443179561/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1178266337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1443179561/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1178266337/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(40051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((171613343/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(153508521/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((320752539/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(114765547/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((320752539/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(114765547/2000000000 : ℝ) :=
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
    have hz : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1443179561/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1178266337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1443179561/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1178266337/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(40051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(40051/60000:ℚ), (63011/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(40051/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163261021/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(474865131/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((320752539/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(114765547/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((171613343/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(153508521/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((320752539/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(114765547/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((320752539/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(114765547/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((320752539/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(114765547/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (29849/60000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((171613343/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(153508521/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((229862377/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(229862377/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((229862377/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(229862377/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37189/60000:ℚ), (99749/60000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37189/60000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((229862377/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((229862377/10000000000:ℚ):ℚ):ℝ)≤(229862377/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell14CertifiedGain11 {p t s : ℝ} {X : Triple}
    (hp : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (5562082647/5000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(5589700867/5000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell14CertifiedGain 11 r j:ℝ) else (moving300BernsteinCell14CertifiedGain 11 r j:ℝ)≤g := by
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
    have hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(13017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(13017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((345772197/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1129205959/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((345772197/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1129205959/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(13017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((345772197/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1129205959/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((345772197/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1129205959/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(13017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((41980983/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(93880209/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((182203623/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(325963101/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((182203623/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(325963101/5000000000 : ℝ) :=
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
    have hz : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((345772197/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (3062082647/2500000000 : ℝ)*(1129205959/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((345772197/2500000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(1129205959/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(13017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(13017/20000:ℚ), (21337/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(13017/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1091889281/10000000000:ℚ):ℚ):ℝ)≤(3062082647/2500000000 : ℝ)*(222864919/2500000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((182203623/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(325963101/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((41980983/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(93880209/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((182203623/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(325963101/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((182203623/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(325963101/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((182203623/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(325963101/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (10583/20000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell14Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((41980983/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(5589700867/5000000000 : ℝ)*(93880209/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(11463/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((88096953/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(88096953/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(11463/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((88096953/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(88096953/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(11463/20000:ℚ), (34183/20000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(11463/20000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell14Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((88096953/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((88096953/5000000000:ℚ):ℚ):ℝ)≤(88096953/5000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300Cell14Closed {p : ℝ} (hpI : (⟨(382/125:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (X : Triple) (hBox : ClosedCyclicBox (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) X)
    (hMean : averageOffDiagonal X=1) : 0≤tripleDeficit p (cyclicConstant p) X := by
  obtain ⟨t, ht, hMax, hLo, hHi⟩ := contact300Cell14 p hpI
  have hp₂ : 2<p := (show (2:ℝ)<(382/125 : ℝ) by norm_num).trans_le (by simpa using hpI.1)
  have hT : (⟨(17017/20000:ℚ), (17337/20000:ℚ)⟩ : RatInterval).Contains t := by
    constructor
    · simpa using ht.1.le
    · simpa using ht.2.le
  have hTL : (1/2:ℝ)≤t := (show (1/2:ℝ)≤(17017/20000 : ℝ) by norm_num).trans ht.1.le
  have hTU : t<2 := ht.2.trans (by norm_num)
  have tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X :=
    movingTube_of_uniform_box hT hBox (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tubeCast : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have controls := moving300BernsteinCell14CertifiedControls (X-cyclicContact t) (cyclicContact_off_mean hMean t)
  refine movingBernsteinDeficit_nonneg (by decide : 0<12) hp₂
    (by norm_num : (17017/20000 : ℝ)<(17337/20000 : ℝ)) ⟨ht.1.le,ht.2.le⟩ ⟨hTL,hTU.le⟩ hTU hMax X
    (fun i r j ↦ (moving300BernsteinCell14CertifiedGain i r j:ℝ)) (cyclicContact_off_mean hMean t) ?_ ?_
    (by simpa [Rat.cast_div] using controls.1)
    (by simpa [Rat.cast_div] using controls.2.1)
    (by simpa [Rat.cast_div] using controls.2.2)
  · intro s hs r
    exact movingTube_nonzero_along_path hT tubeCast hs
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) r
  intro i s hs r j
  fin_cases i
  · exact moving300BernsteinCell14CertifiedGain0 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(0:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain1 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(1:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain2 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(2:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain3 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(3:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain4 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(4:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain5 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(5:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain6 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(6:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain7 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(7:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain8 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(8:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain9 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(9:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain10 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(10:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell14CertifiedGain11 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(11:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

theorem solution {p : ℝ} (ha : (382/125:ℝ)≤p) (hb : p≤(153/50:ℝ)) (X : Triple)
    (box : ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X)
    (mean : averageOffDiagonal X = 1) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact moving300Cell14Closed ⟨by simpa using ha,by simpa using hb⟩ X box mean

#print axioms solution
