-- Prove2me | solution 1 for Hlawka290.bridge_moving_contact_19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:28:10.89822+00:00
-- url     : https://prove2.me/submissions/e7d26756-3bb0-4b82-bd5a-70cc836fdcc0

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

theorem contact300Cell19LoSlope (p : ℝ) (hpI : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0<contactRatioSlopeNumerator p (84567/100000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(84567/100000 : ℝ) := by norm_num
  let v0 : ℝ := (84567/100000 : ℝ)
  have h0 : (⟨(84567/100000:ℚ), (84567/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (84567/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(25/77:ℚ), (250/769:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(15433/100000:ℚ), (15433/100000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(745914174351/1250000000000:ℚ), (5971315845577/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84567/100000:ℚ) (5967313394808,5971315845577)) (right:=powerIntervalFromScaled (84567/100000:ℚ) (5967313394808,5971315845577)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(3245914174351/1250000000000:ℚ), (25971315845577/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(3407958014969/2500000000000:ℚ), (6819004305079/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3245914174351/1250000000000:ℚ) (13631832059876,13637325297823)) (right:=powerIntervalFromScaled (25971315845577/10000000000000:ℚ) (13632514209883,13638008610158)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(31653890599/10000000000000:ℚ), (31891378771/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15433/100000:ℚ) (31653890599,31891378771)) (right:=powerIntervalFromScaled (15433/100000:ℚ) (31653890599,31891378771)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(31653890599/5000000000000:ℚ), (31891378771/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(42163656931629/5000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(10548827705557/1250000000000:ℚ), (42312613001227/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(1998687358447/1000000000000:ℚ), (2002294280769/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10548827705557/1250000000000:ℚ) (19986873584470,20004880030088)) (right:=powerIntervalFromScaled (42312613001227/5000000000000:ℚ) (20004896656116,20022942807690)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14285962253249/10000000000000:ℚ), (14292590178777/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4761987417749/10000000000000:ℚ), (4764196726259/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(3407958014969/1250000000000:ℚ), (6819004305079/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(3620360656031/5000000000000:ℚ), (3644571817923/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(115433/100000:ℚ), (115433/100000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(549690493593/1000000000000:ℚ), (5499455207023/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(8132376852853/10000000000000:ℚ), (2035275918557/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(519/250:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(352815719773/500000000000:ℚ), (7061047270893/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84567/100000:ℚ) (7056314395460,7061047270893)) (right:=powerIntervalFromScaled (84567/100000:ℚ) (7056314395460,7061047270893)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(19025434127771/10000000000000:ℚ), (19066983792811/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407958014969/2500000000000:ℚ) (19025434127771,19049026778459)) (right:=powerIntervalFromScaled (6819004305079/5000000000000:ℚ) (19043334395784,19066983792811)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(3700802639859/10000000000000:ℚ), (1855686241763/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(12819077059/625000000000:ℚ), (206644066413/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15433/100000:ℚ) (205105232944,206644066413)) (right:=powerIntervalFromScaled (15433/100000:ℚ) (205105232944,206644066413)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(12819077059/312500000000:ℚ), (206644066413/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-206644066413/5000000000000:ℚ), (-12819077059/312500000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(4210622830923/1000000000000:ℚ), (21190834058963/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1998687358447/1000000000000:ℚ) (42106228309230,42223022669244)) (right:=powerIntervalFromScaled (2002294280769/1000000000000:ℚ) (42264130110767,42381668117926)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-49076840817/5000000000000:ℚ), (-24197399731/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(1057848757201/1250000000000:ℚ), (1695113841957/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(3063835216481/5000000000000:ℚ), (772245517071/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(3700802639859/5000000000000:ℚ), (1855686241763/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(3749197439321/5000000000000:ℚ), (3760449324343/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(6097977294461/10000000000000:ℚ), (765355195279/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(482887073/1000000000000:ℚ), (79986842107/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Lo : (482887073/1000000000000 : ℝ)≤v72 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Lo
  simp only [zero_sub] at h72Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Lo]

theorem contact300Cell19HiSlope (p : ℝ) (hpI : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : contactRatioSlopeNumerator p (86167/100000 : ℝ)<0 := by
  have hCap : 0≤(1:ℝ)-(86167/100000 : ℝ) := by norm_num
  let v0 : ℝ := (86167/100000 : ℝ)
  have h0 : (⟨(86167/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86167/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(25/77:ℚ), (250/769:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(13833/100000:ℚ), (13833/100000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6173767063/9765625000:ℚ), (98839117307/156250000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86167/100000:ℚ) (6321937472512,6325703507648)) (right:=powerIntervalFromScaled (86167/100000:ℚ) (6321937472512,6325703507648)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(25705017063/9765625000:ℚ), (411339117307/156250000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13691998264919/10000000000000:ℚ), (13698231285887/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25705017063/9765625000:ℚ) (13691998264919,13697594191892)) (right:=powerIntervalFromScaled (411339117307/156250000000:ℚ) (13692634271564,13698231285887)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1412220327/625000000000:ℚ), (5693755111/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13833/100000:ℚ) (22595525232,22775020444)) (right:=powerIntervalFromScaled (13833/100000:ℚ) (22595525232,22775020444)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(1412220327/312500000000:ℚ), (5693755111/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(42163656931629/5000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(42186252456861/5000000000000:ℚ), (423034966429/50000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(19985480391493/10000000000000:ℚ), (20021540237207/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42186252456861/5000000000000:ℚ) (19985480391493,20003483768702)) (right:=powerIntervalFromScaled (423034966429/50000000000:ℚ) (20003497169548,20021540237207)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14285962253249/10000000000000:ℚ), (14292590178777/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4761987417749/10000000000000:ℚ), (4764196726259/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13691998264919/5000000000000:ℚ), (13698231285887/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(7362456292631/10000000000000:ℚ), (7410982180281/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(113833/100000:ℚ), (113833/100000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(2710356568623/5000000000000:ℚ), (5423228059403/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(2067192551379/2500000000000:ℚ), (8277518148641/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(519/250:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(1834210739759/2500000000000:ℚ), (3670606791259/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86167/100000:ℚ) (7336842959036,7341213582518)) (right:=powerIntervalFromScaled (86167/100000:ℚ) (7336842959036,7341213582518)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(19200173375551/10000000000000:ℚ), (3848505793543/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13691998264919/10000000000000:ℚ) (19200173375551,19224321361439)) (right:=powerIntervalFromScaled (13698231285887/10000000000000:ℚ) (19218323123786,19242528967715)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(1906413385513/5000000000000:ℚ), (3823514214651/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(40836270573/2500000000000:ℚ), (16464266929/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13833/100000:ℚ) (163345082292,164642669290)) (right:=powerIntervalFromScaled (13833/100000:ℚ) (163345082292,164642669290)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(40836270573/1250000000000:ℚ), (16464266929/500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-16464266929/500000000000:ℚ), (-40836270573/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(42100135412543/10000000000000:ℚ), (8475098666867/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19985480391493/10000000000000:ℚ) (42100135412543,42216901100670)) (right:=powerIntervalFromScaled (20021540237207/10000000000000:ℚ) (42257984292628,42375493334335)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-3910739661/500000000000:ℚ), (-9636765819/1250000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(342992567551/400000000000:ℚ), (858771094091/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(1578292367057/2500000000000:ℚ), (6364337275249/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(1906413385513/2500000000000:ℚ), (3823514214651/5000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(1925686917151/2500000000000:ℚ), (3862621611261/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(1592306260569/2500000000000:ℚ), (639458409771/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(-40707314741/5000000000000:ℚ), (-4887767027/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Hi : v72≤(-4887767027/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Hi
  simp only [zero_sub] at h72Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Hi]

theorem contact300Cell19MidLower : (699585919/625000000 : ℝ)≤(contactRatioNumerator (769/250 : ℝ) (85367/100000 : ℝ))/(contactRatioGap (769/250 : ℝ) (85367/100000 : ℝ)) := by
  have hCap : 0≤(1:ℝ)-(85367/100000 : ℝ) := by norm_num
  let v0 : ℝ := (769/250 : ℝ)
  have h0 : (⟨(769/250:ℚ), (769/250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (769/250:ℚ)
  let v2 : ℝ := (85367/100000 : ℝ)
  have h2 : (⟨(85367/100000:ℚ), (85367/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85367/100000:ℚ)
  let v4 : ℝ := (0 : ℝ)
  have h4 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v6 : ℝ := (1 : ℝ)
  have h6 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v8 : ℝ := (2 : ℝ)
  have h8 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v10 : ℝ := (3 : ℝ)
  have h10 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(250/769:ℚ), (250/769:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v6 - v2
  have h14 : (⟨(14633/100000:ℚ), (14633/100000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h2) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ v0
  have h16 : (⟨(1536696523623/2500000000000:ℚ), (1229357218899/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85367/100000:ℚ) (6146786094492,6146786094495)) (right:=powerIntervalFromScaled (85367/100000:ℚ) (6146786094492,6146786094495)) h2 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 + v8
  have h18 : (⟨(6536696523623/2500000000000:ℚ), (5229357218899/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h8) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v18 ^ v12
  have h20 : (⟨(13667895904777/10000000000000:ℚ), (683394795239/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6536696523623/2500000000000:ℚ) (13667895904777,13667895904780)) (right:=powerIntervalFromScaled (5229357218899/2000000000000:ℚ) (13667895904777,13667895904780)) h18 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(13537406137/5000000000000:ℚ), (27074812277/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14633/100000:ℚ) (27074812274,27074812277)) (right:=powerIntervalFromScaled (14633/100000:ℚ) (27074812274,27074812277)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v8 * v22
  have h24 : (⟨(13537406137/2500000000000:ℚ), (27074812277/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ v0
  have h26 : (⟨(42163656931629/5000000000000:ℚ), (84327313863261/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84327313863258,84327313863261)) (right:=powerIntervalFromScaled (2:ℚ) (84327313863258,84327313863261)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v24 + v26
  have h28 : (⟨(42190731743903/5000000000000:ℚ), (16876292697563/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h26) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 ^ v12
  have h30 : (⟨(20004174233737/10000000000000:ℚ), (20004174233741/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42190731743903/5000000000000:ℚ) (20004174233737,20004174233740)) (right:=powerIntervalFromScaled (16876292697563/2000000000000:ℚ) (20004174233738,20004174233741)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v10 ^ v12
  have h32 : (⟨(7146295089387/5000000000000:ℚ), (14292590178777/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14292590178774,14292590178777)) (right:=powerIntervalFromScaled (3:ℚ) (14292590178774,14292590178777)) h10 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v10
  have h34 : (⟨(2382098363129/5000000000000:ℚ), (4764196726259/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h10 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v8 * v20
  have h36 : (⟨(13667895904777/5000000000000:ℚ), (683394795239/250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h20) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 - v30
  have h38 : (⟨(7331617575813/10000000000000:ℚ), (7331617575823/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v8 - v2
  have h40 : (⟨(114633/100000:ℚ), (114633/100000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h8 h2) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v34 * v40
  have h42 : (⟨(5461341633211/10000000000000:ℚ), (5461341633213/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v20 - v42
  have h44 : (⟨(2051638567891/2500000000000:ℚ), (8206554271569/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v38
  have h46 : (⟨(2798343676103/2500000000000:ℚ), (2238674940887/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h46Lo : (2798343676103/2500000000000 : ℝ)≤v46 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46] at h46Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h46Lo]

theorem contact300Cell19MidUpper (p : ℝ) (hpI : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : (contactRatioNumerator p (85367/100000 : ℝ))/(contactRatioGap p (85367/100000 : ℝ))≤(5621753567/5000000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(85367/100000 : ℝ) := by norm_num
  let v0 : ℝ := (85367/100000 : ℝ)
  have h0 : (⟨(85367/100000:ℚ), (85367/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85367/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(25/77:ℚ), (250/769:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(14633/100000:ℚ), (14633/100000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6142897378801/10000000000000:ℚ), (1229357218899/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85367/100000:ℚ) (6142897378801,6146786094495)) (right:=powerIntervalFromScaled (85367/100000:ℚ) (6142897378801,6146786094495)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26142897378801/10000000000000:ℚ), (5229357218899/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13661690864633/10000000000000:ℚ), (683394795239/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26142897378801/10000000000000:ℚ) (13661690864633,13667235021130)) (right:=powerIntervalFromScaled (5229357218899/2000000000000:ℚ) (13662350622231,13667895904780)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1074698837/400000000000:ℚ), (27074812277/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14633/100000:ℚ) (26867470925,27074812277)) (right:=powerIntervalFromScaled (14633/100000:ℚ) (26867470925,27074812277)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(1074698837/200000000000:ℚ), (27074812277/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(42163656931629/5000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(21095262201277/2500000000000:ℚ), (42307796434733/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(4996534362409/2500000000000:ℚ), (20022201794441/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21095262201277/2500000000000:ℚ) (19986137449636,20004142273953)) (right:=powerIntervalFromScaled (42307796434733/5000000000000:ℚ) (20004157272192,20022201794441)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(14285962253249/10000000000000:ℚ), (14292590178777/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(4761987417749/10000000000000:ℚ), (4764196726259/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13661690864633/5000000000000:ℚ), (683394795239/250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(292047197393/400000000000:ℚ), (1837413589981/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(114633/100000:ℚ), (114633/100000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(1364702259147/2500000000000:ℚ), (5461341633213/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(410017461571/500000000000:ℚ), (256533964631/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 / v36
  have h44 : (⟨(1394682802387/1250000000000:ℚ), (562175356687/500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h42 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h44Hi : v44≤(562175356687/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44] at h44Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h44Hi]

theorem contact300Cell19Rate (p : ℝ) (hpI : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (t : ℝ) (htI : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t) : |contactRatioRate p t|≤(698122861/10000000000 : ℝ) := by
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
  have h8 : (⟨(25/77:ℚ), (250/769:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13833/100000:ℚ), (15433/100000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := t ^ p
  have h12 : (⟨(745914174351/1250000000000:ℚ), (98839117307/156250000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84567/100000:ℚ) (5967313394808,5971315845577)) (right:=powerIntervalFromScaled (86167/100000:ℚ) (6321937472512,6325703507648)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v12 + v4
  have h14 : (⟨(3245914174351/1250000000000:ℚ), (411339117307/156250000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h4) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(3407958014969/2500000000000:ℚ), (13698231285887/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3245914174351/1250000000000:ℚ) (13631832059876,13637325297823)) (right:=powerIntervalFromScaled (411339117307/156250000000:ℚ) (13692634271564,13698231285887)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v10 ^ p
  have h18 : (⟨(1412220327/625000000000:ℚ), (31891378771/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13833/100000:ℚ) (22595525232,22775020444)) (right:=powerIntervalFromScaled (15433/100000:ℚ) (31653890599,31891378771)) h10 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(1412220327/312500000000:ℚ), (31891378771/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(42163656931629/5000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84327313863258,84561443244912)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v20 + v22
  have h24 : (⟨(42186252456861/5000000000000:ℚ), (42312613001227/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h20 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 ^ v8
  have h26 : (⟨(19985480391493/10000000000000:ℚ), (2002294280769/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42186252456861/5000000000000:ℚ) (19985480391493,20003483768702)) (right:=powerIntervalFromScaled (42312613001227/5000000000000:ℚ) (20004896656116,20022942807690)) h24 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v6 ^ v8
  have h28 : (⟨(14285962253249/10000000000000:ℚ), (14292590178777/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14292590178777)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 / v6
  have h30 : (⟨(4761987417749/10000000000000:ℚ), (4764196726259/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h28 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v16
  have h32 : (⟨(3407958014969/1250000000000:ℚ), (13698231285887/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h16) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v26
  have h34 : (⟨(3620360656031/5000000000000:ℚ), (7410982180281/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v4 - t
  have h36 : (⟨(113833/100000:ℚ), (115433/100000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 * v36
  have h38 : (⟨(2710356568623/5000000000000:ℚ), (5499455207023/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h36) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v16 - v38
  have h40 : (⟨(8132376852853/10000000000000:ℚ), (8277518148641/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := p - v2
  have h42 : (⟨(519/250:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t ^ v42
  have h44 : (⟨(352815719773/500000000000:ℚ), (3670606791259/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84567/100000:ℚ) (7056314395460,7061047270893)) (right:=powerIntervalFromScaled (86167/100000:ℚ) (7336842959036,7341213582518)) htI h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v16 ^ v42
  have h46 : (⟨(19025434127771/10000000000000:ℚ), (3848505793543/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407958014969/2500000000000:ℚ) (19025434127771,19049026778459)) (right:=powerIntervalFromScaled (13698231285887/10000000000000:ℚ) (19218323123786,19242528967715)) h16 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v46
  have h48 : (⟨(1833520533423/5000000000000:ℚ), (1929315655353/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h46 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v10 ^ v42
  have h50 : (⟨(40836270573/2500000000000:ℚ), (206644066413/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13833/100000:ℚ) (163345082292,164642669290)) (right:=powerIntervalFromScaled (15433/100000:ℚ) (205105232944,206644066413)) h10 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 * v50
  have h52 : (⟨(40836270573/1250000000000:ℚ), (206644066413/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h50) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v0 - v52
  have h54 : (⟨(-206644066413/5000000000000:ℚ), (-40836270573/1250000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v26 ^ v42
  have h56 : (⟨(42100135412543/10000000000000:ℚ), (21190834058963/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19985480391493/10000000000000:ℚ) (42100135412543,42216901100670)) (right:=powerIntervalFromScaled (2002294280769/1000000000000:ℚ) (42264130110767,42381668117926)) h26 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v54 / v56
  have h58 : (⟨(-4908394341/500000000000:ℚ), (-19270723587/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h56 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v48 + v30
  have h60 : (⟨(1685805696919/2000000000000:ℚ), (1724565607393/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_add h48 h30) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v60 * v34
  have h62 : (⟨(3051612309419/5000000000000:ℚ), (3195181246279/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h34) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v4 * v48
  have h64 : (⟨(1833520533423/2500000000000:ℚ), (1929315655353/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h48) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v64 - v58
  have h66 : (⟨(185279125701/250000000000:ℚ), (976928813529/1250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h58) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v40 * v66
  have h68 : (⟨(602703869267/1000000000000:ℚ), (3234618393567/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h40 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v62 - v68
  have h70 : (⟨(-45751521037/1250000000000:ℚ), (22707737493/625000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h62 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v34
  have h72 : (⟨(2621402255947/5000000000000:ℚ), (1098453137529/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h34) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-139624572103/2000000000000:ℚ), (692995130877/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h74Lo : (-139624572103/2000000000000 : ℝ)≤v74 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.1
  have h74Hi : v74≤(692995130877/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72,v74] at h74Lo h74Hi
  simp only [zero_sub] at h74Lo h74Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  apply abs_le.mpr
  exact ⟨by nlinarith only [h74Lo],by nlinarith only [h74Hi]⟩

theorem contact300Cell19 (p : ℝ) (hpI : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    ∃ t∈Ioo (84567/100000 : ℝ) (86167/100000 : ℝ), IsLocalMax (cyclicRatio p) t ∧
      (699585919/625000000 : ℝ)≤cyclicRatio p t ∧ cyclicRatio p t≤(11249092117/10000000000 : ℝ) := by
  have hp0 : (769/250 : ℝ)≤p := by simpa using hpI.1
  have hp : 1<p := by linarith only [hp0]
  have hLo : (699585919/625000000 : ℝ)≤cyclicRatio p (((84567/100000 : ℝ)+(86167/100000 : ℝ))/2) := by
    have a := contact300Cell19MidLower
    have b := cyclicRatio_monotone_exponent (by norm_num : 1<(769/250 : ℝ)) hp0
      (show (85367/100000 : ℝ)∈Icc (1/2:ℝ) 2 by constructor <;> norm_num)
    have midpoint : ((84567/100000 : ℝ)+(86167/100000 : ℝ))/2=(85367/100000 : ℝ) := by norm_num
    rw [midpoint]
    rw [contactRatio_eq (by norm_num : 1<(769/250 : ℝ)) (by norm_num : 0≤(85367/100000 : ℝ)) (by norm_num : (85367/100000 : ℝ)≤2)] at b
    exact a.trans b
  have hU : cyclicRatio p (((84567/100000 : ℝ)+(86167/100000 : ℝ))/2)≤(5621753567/5000000000 : ℝ) := by
    have midpoint : ((84567/100000 : ℝ)+(86167/100000 : ℝ))/2=(85367/100000 : ℝ) := by norm_num
    rw [midpoint,contactRatio_eq hp (by norm_num : 0≤(85367/100000 : ℝ)) (by norm_num : (85367/100000 : ℝ)≤2)]
    exact contact300Cell19MidUpper p hpI
  refine contact_of_certified_scalar_bounds (speed := (698122861/10000000000 : ℝ)) hp (by norm_num) (by norm_num) (by norm_num)
    (contact300Cell19LoSlope p hpI) (contact300Cell19HiSlope p hpI) hLo hU ?_ (by norm_num)
  intro s hs
  apply contact300Cell19Rate p hpI s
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

def moving300BernsteinCell19CertifiedGain : Fin 12 → Fin 7 → Fin 3 → ℚ := ![![![(1991407437/10000000000:ℚ),(1991407437/10000000000:ℚ),(1163879/5000000:ℚ)],![(1991407437/10000000000:ℚ),(1163879/5000000:ℚ),(1991407437/10000000000:ℚ)],![(1828171/2000000000:ℚ),(579737/50000000:ℚ),(579737/50000000:ℚ)],![(1163879/5000000:ℚ),(1991407437/10000000000:ℚ),(1991407437/10000000000:ℚ)],![(579737/50000000:ℚ),(1828171/2000000000:ℚ),(579737/50000000:ℚ)],![(579737/50000000:ℚ),(579737/50000000:ℚ),(1828171/2000000000:ℚ)],![(182993323/2000000000:ℚ),(182993323/2000000000:ℚ),(182993323/2000000000:ℚ)]],![![(1904322223/10000000000:ℚ),(1904322223/10000000000:ℚ),(276975483/1250000000:ℚ)],![(1904322223/10000000000:ℚ),(276975483/1250000000:ℚ),(1904322223/10000000000:ℚ)],![(13853181/10000000000:ℚ),(73041207/5000000000:ℚ),(73041207/5000000000:ℚ)],![(276975483/1250000000:ℚ),(1904322223/10000000000:ℚ),(1904322223/10000000000:ℚ)],![(73041207/5000000000:ℚ),(13853181/10000000000:ℚ),(73041207/5000000000:ℚ)],![(73041207/5000000000:ℚ),(73041207/5000000000:ℚ),(13853181/10000000000:ℚ)],![(407920919/5000000000:ℚ),(407920919/5000000000:ℚ),(407920919/5000000000:ℚ)]],![![(455540339/2500000000:ℚ),(455540339/2500000000:ℚ),(422167517/2000000000:ℚ)],![(455540339/2500000000:ℚ),(422167517/2000000000:ℚ),(455540339/2500000000:ℚ)],![(4012091/2000000000:ℚ),(35991627/2000000000:ℚ),(35991627/2000000000:ℚ)],![(422167517/2000000000:ℚ),(455540339/2500000000:ℚ),(455540339/2500000000:ℚ)],![(35991627/2000000000:ℚ),(4012091/2000000000:ℚ),(35991627/2000000000:ℚ)],![(35991627/2000000000:ℚ),(35991627/2000000000:ℚ),(4012091/2000000000:ℚ)],![(73052583/1000000000:ℚ),(73052583/1000000000:ℚ),(73052583/1000000000:ℚ)]],![![(173520257/1000000000:ℚ),(173520257/1000000000:ℚ),(1006163893/5000000000:ℚ)],![(173520257/1000000000:ℚ),(1006163893/5000000000:ℚ),(173520257/1000000000:ℚ)],![(28060157/10000000000:ℚ),(54488381/2500000000:ℚ),(54488381/2500000000:ℚ)],![(1006163893/5000000000:ℚ),(173520257/1000000000:ℚ),(173520257/1000000000:ℚ)],![(54488381/2500000000:ℚ),(28060157/10000000000:ℚ),(54488381/2500000000:ℚ)],![(54488381/2500000000:ℚ),(54488381/2500000000:ℚ),(28060157/10000000000:ℚ)],![(656696153/10000000000:ℚ),(656696153/10000000000:ℚ),(656696153/10000000000:ℚ)]],![![(102938201/625000000:ℚ),(102938201/625000000:ℚ),(1919790401/10000000000:ℚ)],![(102938201/625000000:ℚ),(1919790401/10000000000:ℚ),(102938201/625000000:ℚ)],![(38192047/10000000000:ℚ),(130242061/5000000000:ℚ),(130242061/5000000000:ℚ)],![(1919790401/10000000000:ℚ),(102938201/625000000:ℚ),(102938201/625000000:ℚ)],![(130242061/5000000000:ℚ),(38192047/10000000000:ℚ),(130242061/5000000000:ℚ)],![(130242061/5000000000:ℚ),(130242061/5000000000:ℚ),(38192047/10000000000:ℚ)],![(592483659/10000000000:ℚ),(592483659/10000000000:ℚ),(592483659/10000000000:ℚ)]],![![(24376019/156250000:ℚ),(24376019/156250000:ℚ),(14662271/80000000:ℚ)],![(24376019/156250000:ℚ),(14662271/80000000:ℚ),(24376019/156250000:ℚ)],![(6355017/1250000000:ℚ),(307994043/10000000000:ℚ),(307994043/10000000000:ℚ)],![(14662271/80000000:ℚ),(24376019/156250000:ℚ),(24376019/156250000:ℚ)],![(307994043/10000000000:ℚ),(6355017/1250000000:ℚ),(307994043/10000000000:ℚ)],![(307994043/10000000000:ℚ),(307994043/10000000000:ℚ),(6355017/1250000000:ℚ)],![(10334821/200000000:ℚ),(10334821/200000000:ℚ),(10334821/200000000:ℚ)]],![![(737406219/5000000000:ℚ),(737406219/5000000000:ℚ),(1750904907/10000000000:ℚ)],![(737406219/5000000000:ℚ),(1750904907/10000000000:ℚ),(737406219/5000000000:ℚ)],![(16608203/2500000000:ℚ),(180474751/5000000000:ℚ),(180474751/5000000000:ℚ)],![(1750904907/10000000000:ℚ),(737406219/5000000000:ℚ),(737406219/5000000000:ℚ)],![(180474751/5000000000:ℚ),(16608203/2500000000:ℚ),(180474751/5000000000:ℚ)],![(180474751/5000000000:ℚ),(180474751/5000000000:ℚ),(16608203/2500000000:ℚ)],![(110808759/2500000000:ℚ),(110808759/2500000000:ℚ),(110808759/2500000000:ℚ)]],![![(347907531/2500000000:ℚ),(347907531/2500000000:ℚ),(418446169/2500000000:ℚ)],![(347907531/2500000000:ℚ),(418446169/2500000000:ℚ),(347907531/2500000000:ℚ)],![(42720119/5000000000:ℚ),(419833683/10000000000:ℚ),(419833683/10000000000:ℚ)],![(418446169/2500000000:ℚ),(347907531/2500000000:ℚ),(347907531/2500000000:ℚ)],![(419833683/10000000000:ℚ),(42720119/5000000000:ℚ),(419833683/10000000000:ℚ)],![(419833683/10000000000:ℚ),(419833683/10000000000:ℚ),(42720119/5000000000:ℚ)],![(15099193/400000000:ℚ),(15099193/400000000:ℚ),(15099193/400000000:ℚ)]],![![(1310828413/10000000000:ℚ),(1310828413/10000000000:ℚ),(80052657/500000000:ℚ)],![(1310828413/10000000000:ℚ),(80052657/500000000:ℚ),(1310828413/10000000000:ℚ)],![(1354599/125000000:ℚ),(60642003/1250000000:ℚ),(60642003/1250000000:ℚ)],![(80052657/500000000:ℚ),(1310828413/10000000000:ℚ),(1310828413/10000000000:ℚ)],![(60642003/1250000000:ℚ),(1354599/125000000:ℚ),(60642003/1250000000:ℚ)],![(60642003/1250000000:ℚ),(60642003/1250000000:ℚ),(1354599/125000000:ℚ)],![(159705469/5000000000:ℚ),(159705469/5000000000:ℚ),(159705469/5000000000:ℚ)]],![![(1232654869/10000000000:ℚ),(1232654869/10000000000:ℚ),(191552829/1250000000:ℚ)],![(1232654869/10000000000:ℚ),(191552829/1250000000:ℚ),(1232654869/10000000000:ℚ)],![(33936289/2500000000:ℚ),(139334291/2500000000:ℚ),(139334291/2500000000:ℚ)],![(191552829/1250000000:ℚ),(1232654869/10000000000:ℚ),(1232654869/10000000000:ℚ)],![(139334291/2500000000:ℚ),(33936289/2500000000:ℚ),(139334291/2500000000:ℚ)],![(139334291/2500000000:ℚ),(139334291/2500000000:ℚ),(33936289/2500000000:ℚ)],![(134322071/5000000000:ℚ),(134322071/5000000000:ℚ),(134322071/5000000000:ℚ)]],![![(144662459/1250000000:ℚ),(144662459/1250000000:ℚ),(1467623161/10000000000:ℚ)],![(144662459/1250000000:ℚ),(1467623161/10000000000:ℚ),(144662459/1250000000:ℚ)],![(8405349/500000000:ℚ),(636888571/10000000000:ℚ),(636888571/10000000000:ℚ)],![(1467623161/10000000000:ℚ),(144662459/1250000000:ℚ),(144662459/1250000000:ℚ)],![(636888571/10000000000:ℚ),(8405349/500000000:ℚ),(636888571/10000000000:ℚ)],![(636888571/10000000000:ℚ),(636888571/10000000000:ℚ),(8405349/500000000:ℚ)],![(221471701/10000000000:ℚ),(221471701/10000000000:ℚ),(221471701/10000000000:ℚ)]],![![(1084901209/10000000000:ℚ),(1084901209/10000000000:ℚ),(1406393339/10000000000:ℚ)],![(1084901209/10000000000:ℚ),(1406393339/10000000000:ℚ),(1084901209/10000000000:ℚ)],![(205968283/10000000000:ℚ),(22630807/312500000:ℚ),(22630807/312500000:ℚ)],![(1406393339/10000000000:ℚ),(1084901209/10000000000:ℚ),(1084901209/10000000000:ℚ)],![(22630807/312500000:ℚ),(205968283/10000000000:ℚ),(22630807/312500000:ℚ)],![(22630807/312500000:ℚ),(22630807/312500000:ℚ),(205968283/10000000000:ℚ)],![(21168197/1250000000:ℚ),(21168197/1250000000:ℚ),(21168197/1250000000:ℚ)]]]

private def moving300BernsteinCell19CertifiedMean : Fin 7 → Fin 3 → ℚ :=
  ![![(81180714877/960000000000:ℚ),(81180714877/960000000000:ℚ),(143005806017/1440000000000:ℚ)],![(81180714877/960000000000:ℚ),(143005806017/1440000000000:ℚ),(81180714877/960000000000:ℚ)],![(-624044377/288000000000:ℚ),(-746731139/57600000000:ℚ),(-746731139/57600000000:ℚ)],![(143005806017/1440000000000:ℚ),(81180714877/960000000000:ℚ),(81180714877/960000000000:ℚ)],![(-746731139/57600000000:ℚ),(-624044377/288000000000:ℚ),(-746731139/57600000000:ℚ)],![(-746731139/57600000000:ℚ),(-746731139/57600000000:ℚ),(-624044377/288000000000:ℚ)],![(406717273/12800000000:ℚ),(406717273/12800000000:ℚ),(406717273/12800000000:ℚ)]]

private theorem moving300BernsteinCell19CertifiedMeanEq : movingBernsteinMeanGainQ moving300BernsteinCell19CertifiedGain = moving300BernsteinCell19CertifiedMean := by
  have entry : ∀ r j, movingBernsteinMeanGainQ moving300BernsteinCell19CertifiedGain r j = moving300BernsteinCell19CertifiedMean r j := by decide +kernel
  exact funext fun r ↦ funext (entry r)

private def moving300BernsteinCell19CertifiedLeft : Fin 8 → Fin 8 → ℤ :=
  ![![(299978013:ℤ),(0:ℤ),(-912099:ℤ),(-84575176:ℤ),(-143128416:ℤ),(-912099:ℤ),(-143128416:ℤ),(-84575176:ℤ)],![(0:ℤ),(1302337395:ℤ),(659068467:ℤ),(-142216316:ℤ),(895965789:ℤ),(643268928:ℤ),(406371606:ℤ),(142216316:ℤ)],![(-912099:ℤ),(659068467:ℤ),(936904559:ℤ),(912099:ℤ),(277836092:ℤ),(713249371:ℤ),(223655188:ℤ),(0:ℤ)],![(-84575176:ℤ),(-142216316:ℤ),(912099:ℤ),(299978013:ℤ),(912099:ℤ),(-142216316:ℤ),(0:ℤ),(-84575176:ℤ)],![(-143128416:ℤ),(895965789:ℤ),(277836092:ℤ),(912099:ℤ),(921105020:ℤ),(460552510:ℤ),(207855649:ℤ),(142216316:ℤ)],![(-912099:ℤ),(643268928:ℤ),(713249371:ℤ),(-142216316:ℤ),(460552510:ℤ),(921105020:ℤ),(25139231:ℤ),(143128416:ℤ)],![(-143128416:ℤ),(406371606:ℤ),(223655188:ℤ),(0:ℤ),(207855649:ℤ),(25139231:ℤ),(431510837:ℤ),(143128416:ℤ)],![(-84575176:ℤ),(142216316:ℤ),(0:ℤ),(-84575176:ℤ),(142216316:ℤ),(143128416:ℤ),(143128416:ℤ),(299978013:ℤ)]]

private theorem moving300BernsteinCell19CertifiedLeftSymmetric : ∀ i j, moving300BernsteinCell19CertifiedLeft i j=moving300BernsteinCell19CertifiedLeft j i := by decide +kernel

private theorem moving300BernsteinCell19CertifiedLeftRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell19CertifiedGain (84567/100000:ℚ) (84567/100000:ℚ) i j-(moving300BernsteinCell19CertifiedLeft i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell19CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell19CertifiedLeftChecked :
    check 8 (fun i j => moving300BernsteinCell19CertifiedLeft i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell19CertifiedMiddle : Fin 8 → Fin 8 → ℤ :=
  ![![(297651986:ℤ),(0:ℤ),(-5350003:ℤ),(-83412162:ℤ),(-144470727:ℤ),(-5350003:ℤ),(-144470727:ℤ),(-83412162:ℤ)],![(0:ℤ),(1301808812:ℤ),(658400026:ℤ),(-139120723:ℤ),(892723251:ℤ),(643408786:ℤ),(409085561:ℤ),(139120723:ℤ)],![(-5350003:ℤ),(658400026:ℤ),(934737976:ℤ),(5350003:ℤ),(276337949:ℤ),(709187833:ℤ),(225550143:ℤ),(0:ℤ)],![(-83412162:ℤ),(-139120723:ℤ),(5350003:ℤ),(297651986:ℤ),(5350003:ℤ),(-139120723:ℤ),(0:ℤ),(-83412162:ℤ)],![(-144470727:ℤ),(892723251:ℤ),(276337949:ℤ),(5350003:ℤ),(919746736:ℤ),(459873368:ℤ),(210558903:ℤ),(139120723:ℤ)],![(-5350003:ℤ),(643408786:ℤ),(709187833:ℤ),(-139120723:ℤ),(459873368:ℤ),(919746736:ℤ),(27023484:ℤ),(144470727:ℤ)],![(-144470727:ℤ),(409085561:ℤ),(225550143:ℤ),(0:ℤ),(210558903:ℤ),(27023484:ℤ),(436109046:ℤ),(144470727:ℤ)],![(-83412162:ℤ),(139120723:ℤ),(0:ℤ),(-83412162:ℤ),(139120723:ℤ),(144470727:ℤ),(144470727:ℤ),(297651986:ℤ)]]

private theorem moving300BernsteinCell19CertifiedMiddleSymmetric : ∀ i j, moving300BernsteinCell19CertifiedMiddle i j=moving300BernsteinCell19CertifiedMiddle j i := by decide +kernel

private theorem moving300BernsteinCell19CertifiedMiddleRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell19CertifiedGain (84567/100000:ℚ) (86167/100000:ℚ) i j-(moving300BernsteinCell19CertifiedMiddle i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell19CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell19CertifiedMiddleChecked :
    check 8 (fun i j => moving300BernsteinCell19CertifiedMiddle i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell19CertifiedRight : Fin 8 → Fin 8 → ℤ :=
  ![![(295356276:ℤ),(0:ℤ),(-9741320:ℤ),(-82264307:ℤ),(-145814147:ℤ),(-9741320:ℤ),(-145814147:ℤ),(-82264307:ℤ)],![(0:ℤ),(1301435665:ℤ),(657808194:ℤ),(-136072827:ℤ),(889593962:ℤ),(643627472:ℤ),(411841703:ℤ),(136072827:ℤ)],![(-9741320:ℤ),(657808194:ℤ),(932724609:ℤ),(9741320:ℤ),(274916416:ℤ),(705238434:ℤ),(227486175:ℤ),(0:ℤ)],![(-82264307:ℤ),(-136072827:ℤ),(9741320:ℤ),(295356276:ℤ),(9741320:ℤ),(-136072827:ℤ),(0:ℤ),(-82264307:ℤ)],![(-145814147:ℤ),(889593962:ℤ),(274916416:ℤ),(9741320:ℤ),(918543887:ℤ),(459271944:ℤ),(213305453:ℤ),(136072827:ℤ)],![(-9741320:ℤ),(643627472:ℤ),(705238434:ℤ),(-136072827:ℤ),(459271944:ℤ),(918543887:ℤ),(28949925:ℤ),(145814147:ℤ)],![(-145814147:ℤ),(411841703:ℤ),(227486175:ℤ),(0:ℤ),(213305453:ℤ),(28949925:ℤ),(440791628:ℤ),(145814147:ℤ)],![(-82264307:ℤ),(136072827:ℤ),(0:ℤ),(-82264307:ℤ),(136072827:ℤ),(145814147:ℤ),(145814147:ℤ),(295356276:ℤ)]]

private theorem moving300BernsteinCell19CertifiedRightSymmetric : ∀ i j, moving300BernsteinCell19CertifiedRight i j=moving300BernsteinCell19CertifiedRight j i := by decide +kernel

private theorem moving300BernsteinCell19CertifiedRightRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell19CertifiedGain (86167/100000:ℚ) (86167/100000:ℚ) i j-(moving300BernsteinCell19CertifiedRight i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell19CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell19CertifiedRightChecked :
    check 8 (fun i j => moving300BernsteinCell19CertifiedRight i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

theorem moving300BernsteinCell19CertifiedControls (Z : Triple) (hZ : averageOffDiagonal Z=0) :
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell19CertifiedGain i r j:ℝ)) ((84567/100000:ℚ):ℚ) ((84567/100000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell19CertifiedGain i r j:ℝ)) ((84567/100000:ℚ):ℚ) ((86167/100000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell19CertifiedGain i r j:ℝ)) ((86167/100000:ℚ):ℚ) ((86167/100000:ℚ):ℚ) Z := by
  refine ⟨?_,?_,?_⟩
  · exact movingBernsteinControl_of_rational moving300BernsteinCell19CertifiedGain (84567/100000:ℚ) (84567/100000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell19CertifiedLeft moving300BernsteinCell19CertifiedLeftSymmetric moving300BernsteinCell19CertifiedLeftRounding moving300BernsteinCell19CertifiedLeftChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell19CertifiedGain (84567/100000:ℚ) (86167/100000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell19CertifiedMiddle moving300BernsteinCell19CertifiedMiddleSymmetric moving300BernsteinCell19CertifiedMiddleRounding moving300BernsteinCell19CertifiedMiddleChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell19CertifiedGain (86167/100000:ℚ) (86167/100000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell19CertifiedRight moving300BernsteinCell19CertifiedRightSymmetric moving300BernsteinCell19CertifiedRightRounding moving300BernsteinCell19CertifiedRightChecked

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell19Weight0Corner0 : MinorBoxPowers := ⟨⟨(5612460953138,5616672576535),(5612460953138,5616672576535)⟩,⟨(9545168292827,9545745359138),(9545168292827,9545745359138)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(8034371476967,8040886609629),(8034371476967,8040886609629)⟩,⟨(48362380380513,48381598963922),(48379488953434,48398718650725)⟩⟩
private theorem minor300Cell19Weight0Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1607691713/10000000000 : ℝ)≤minorWeight p (248701/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (248701/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1607691713/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight0Corner0.range
    (RatInterval.point (248701/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight0Corner1 : MinorBoxPowers := ⟨⟨(5612460953138,5616672576535),(5612460953138,5616672576535)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(8298968278701,8304701276201),(8298968278701,8304701276201)⟩,⟨(51316694481671,51337854393436),(51334366950493,51355538606748)⟩⟩
private theorem minor300Cell19Weight0Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1607691713/10000000000 : ℝ)≤minorWeight p (248701/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (248701/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1607691713/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight0Corner1.range
    (RatInterval.point (248701/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight0Corner2 : MinorBoxPowers := ⟨⟨(6706191024296,6709671778187),(6706191024296,6709671778187)⟩,⟨(9545168292827,9545745359138),(9545168292827,9545745359138)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(8551947438641,8556903494496),(8551947438641,8556903494496)⟩,⟨(51869127225358,51890654987539),(51884348593627,51905886512399)⟩⟩
private theorem minor300Cell19Weight0Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1607691713/10000000000 : ℝ)≤minorWeight p (263501/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (263501/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1607691713/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight0Corner2.range
    (RatInterval.point (263501/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight0Corner3 : MinorBoxPowers := ⟨⟨(6706191024296,6709671778187),(6706191024296,6709671778187)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(8833589624012,8837648237195),(8833589624012,8837648237195)⟩,⟨(54906477219499,54930053574529),(54922206026610,54945793102593)⟩⟩
private theorem minor300Cell19Weight0Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1607691713/10000000000 : ℝ)≤minorWeight p (263501/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (263501/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1607691713/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight0Corner3.range
    (RatInterval.point (263501/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight0 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1607691713/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight0Corner0Sound p hp) (minor300Cell19Weight0Corner1Sound p hp) (minor300Cell19Weight0Corner2Sound p hp) (minor300Cell19Weight0Corner3Sound p hp)

private def minor300Cell19Weight1Corner0 : MinorBoxPowers := ⟨⟨(9545168292827,9545745359138),(9545168292827,9545745359138)⟩,⟨(9545168292827,9545745359138),(9545168292827,9545745359138)⟩,⟨(6706191024296,6709671778187),(6706191024296,6709671778187)⟩,⟨(9678816537816,9679986865590),(9678816537816,9679986865590)⟩,⟨(48901812478291,48921382213587),(48916529457051,48936108793707)⟩⟩
private theorem minor300Cell19Weight1Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (939616167/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (263501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (263501/300000:ℚ))
  have h0 : (((939616167/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (263501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight1Corner1 : MinorBoxPowers := ⟨⟨(9545168292827,9545745359138),(9545168292827,9545745359138)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(6706191024296,6709671778187),(6706191024296,6709671778187)⟩,⟨(9997570021870,9997579020702),(9997570021870,9997579020702)⟩,⟨(51869127225358,51890654987539),(51884348593627,51905886512399)⟩⟩
private theorem minor300Cell19Weight1Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (939616167/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (263501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (263501/300000:ℚ))
  have h0 : (((939616167/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (263501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight1Corner2 : MinorBoxPowers := ⟨⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(9545168292827,9545745359138),(9545168292827,9545745359138)⟩,⟨(6706191024296,6709671778187),(6706191024296,6709671778187)⟩,⟨(9997570021870,9997579020702),(9997570021870,9997579020702)⟩,⟨(51869127225358,51890654987539),(51884348593627,51905886512399)⟩⟩
private theorem minor300Cell19Weight1Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (939616167/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (263501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (263501/300000:ℚ))
  have h0 : (((939616167/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (263501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight1Corner3 : MinorBoxPowers := ⟨⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(10468622658893,10469246130525),(10468622658893,10469246130525)⟩,⟨(6706191024296,6709671778187),(6706191024296,6709671778187)⟩,⟨(10325591104929,10326821047977),(10325591104929,10326821047977)⟩,⟨(54906477219499,54930053574529),(54922206026610,54945793102593)⟩⟩
private theorem minor300Cell19Weight1Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (939616167/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (263501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (263501/300000:ℚ))
  have h0 : (((939616167/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (263501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight1 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (939616167/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight1Corner0Sound p hp) (minor300Cell19Weight1Corner1Sound p hp) (minor300Cell19Weight1Corner2Sound p hp) (minor300Cell19Weight1Corner3Sound p hp)

private theorem minor300Cell19Weight2First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (55799/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (55799/300000 : ℝ)
  have h2 : (⟨(55799/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10145808647/10000000000000:ℚ), (28311825957/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31999/300000:ℚ) (10145808647,10237044865)) (right:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(16099341299173/2000000000000:ℚ), (80715320685711/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) (right:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(628959783629/78125000000:ℚ), (646175554701/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(43312686539827/5000000000000:ℚ), (17446739976927/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(28121980353/5000000000000:ℚ), (28311825957/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) (right:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(229250383837/10000000000000:ℚ), (23102449981/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(21598587144961/2500000000000:ℚ), (43502224750399/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (21598587144961/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight2Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((55799/300000 : ℝ)^p+(197/100 : ℝ)^p) (55799/300000 : ℝ) := by
  let v0 : ℝ := (55799/300000 : ℝ)
  have h0 : (⟨(55799/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55799/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(28121980353/5000000000000:ℚ), (28311825957/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) (right:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(16099341299173/2000000000000:ℚ), (80715320685711/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) (right:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(80552950456571/10000000000000:ℚ), (646175554701/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8667497469127/1000000000000:ℚ), (17446739976927/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(229250383837/10000000000000:ℚ), (23102449981/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4322197509573/500000000000:ℚ), (43502224750399/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4322197509573/500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight2Data : MinorBoxPowers := ⟨⟨(56243960706,56623651914),(56243960706,56623651914)⟩,⟨(56243960706,56623651914),(56243960706,56623651914)⟩,⟨(80496706495865,80715320685711),(80496706495865,80715320685711)⟩,⟨(264320683065,267901476197),(264320683065,267901476197)⟩,⟨(329689999684313,329980634922466),(331194158037661,331486499615762)⟩⟩

theorem minor300Cell19Weight2 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(406293/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight2First p hp y hy)
  have boundY : minorWeight p (55799/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (55799/300000 : ℝ) (55799/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (55799/300000 : ℝ) y,minorWeight_swap p (55799/300000 : ℝ) (55799/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(55799/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (55799/300000:ℚ)) (RatInterval.point_contains (55799/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor300Cell19Weight2Data.range (RatInterval.point (55799/300000:ℚ)) (RatInterval.point (55799/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((406293/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight3First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(31999/300000 : ℝ)^p) (55799/300000 : ℝ) := by
  let v0 : ℝ := (31999/300000 : ℝ)
  have h0 : (⟨(31999/300000:ℚ), (31999/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31999/300000:ℚ)
  let v2 : ℝ := (55799/300000 : ℝ)
  have h2 : (⟨(55799/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(16099341299173/2000000000000:ℚ), (11066182031041/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) (right:=powerIntervalFromScaled (203/100:ℚ) (88279082867257,88529456248328)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10145808647/10000000000000:ℚ), (2047408973/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31999/300000:ℚ) (10145808647,10237044865)) (right:=powerIntervalFromScaled (31999/300000:ℚ) (10145808647,10237044865)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(628959783629/78125000000:ℚ), (88539693293193/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(43312686539827/5000000000000:ℚ), (95622868756649/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(28121980353/5000000000000:ℚ), (28311825957/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) (right:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(229250383837/10000000000000:ℚ), (23102449981/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(21598587144961/2500000000000:ℚ), (23848404593203/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (21598587144961/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight3Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((55799/300000 : ℝ)^p+(31999/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (55799/300000 : ℝ)
  have h0 : (⟨(55799/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55799/300000:ℚ)
  let v2 : ℝ := (31999/300000 : ℝ)
  have h2 : (⟨(31999/300000:ℚ), (31999/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31999/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28121980353/5000000000000:ℚ), (28311825957/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) (right:=powerIntervalFromScaled (55799/300000:ℚ) (56243960706,56623651914)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(10145808647/10000000000000:ℚ), (2047408973/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31999/300000:ℚ) (10145808647,10237044865)) (right:=powerIntervalFromScaled (31999/300000:ℚ) (10145808647,10237044865)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(66389769353/10000000000000:ℚ), (66860696779/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(71435391823/10000000000000:ℚ), (36104776261/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(16099341299173/2000000000000:ℚ), (80715320685711/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) (right:=powerIntervalFromScaled (197/100:ℚ) (80496706495865,80715320685711)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(65620915135429/2000000000000:ℚ), (329318508397701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-164623536502939/5000000000000:ℚ), (-328032366124623/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-328032366124623/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight3Data : MinorBoxPowers := ⟨⟨(56243960706,56623651914),(56243960706,56623651914)⟩,⟨(80496706495865,80715320685711),(80496706495865,80715320685711)⟩,⟨(10145808647,10237044865),(10145808647,10237044865)⟩,⟨(3381341994407,3394948672695),(3381341994407,3394948672695)⟩,⟨(329374273639202,329664550932609),(330875873314010,331167853681047)⟩⟩

theorem minor300Cell19Weight3 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(31999/300000 : ℝ)^p) : minorWeight p x y z≤(103072673/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(31999/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight3First p hp y hy)
  have boundY : minorWeight p (55799/300000 : ℝ) y (31999/300000 : ℝ)≤minorWeight p (55799/300000 : ℝ) (197/100 : ℝ) (31999/300000 : ℝ) := by
    rw [minorWeight_swap p (55799/300000 : ℝ) y,minorWeight_swap p (55799/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(55799/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (55799/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (31999/300000:ℚ))
  have exactUpper : ((minor300Cell19Weight3Data.range (RatInterval.point (55799/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (31999/300000:ℚ))).hi:ℝ)≤
      (((103072673/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight4Corner0 : MinorBoxPowers := ⟨⟨(13096670871746,13101266122254),(13096670871746,13101266122254)⟩,⟨(13096670871746,13101266122254),(13096670871746,13101266122254)⟩,⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(12077218761863,12085695356028),(12077218761863,12085695356028)⟩,⟨(118503039781363,118576916707971),(118603134168876,118677098754022)⟩⟩
private theorem minor300Cell19Weight4Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (182993323/2000000000 : ℝ)≤minorWeight p (327499/300000 : ℝ) (327499/300000 : ℝ) (360299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (327499/300000:ℚ))
    (RatInterval.point_contains (327499/300000:ℚ)) (RatInterval.point_contains (360299/300000:ℚ))
  have h0 : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight4Corner0.range
    (RatInterval.point (327499/300000:ℚ)) (RatInterval.point (327499/300000:ℚ))
    (RatInterval.point (360299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight4Corner1 : MinorBoxPowers := ⟨⟨(13096670871746,13101266122254),(13096670871746,13101266122254)⟩,⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(13383522873028,13398030669198),(13383522873028,13398030669198)⟩,⟨(139465543523026,139558218723347),(139612536409734,139705346384897)⟩⟩
private theorem minor300Cell19Weight4Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (182993323/2000000000 : ℝ)≤minorWeight p (327499/300000 : ℝ) (360299/300000 : ℝ) (360299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (327499/300000:ℚ))
    (RatInterval.point_contains (360299/300000:ℚ)) (RatInterval.point_contains (360299/300000:ℚ))
  have h0 : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight4Corner1.range
    (RatInterval.point (327499/300000:ℚ)) (RatInterval.point (360299/300000:ℚ))
    (RatInterval.point (360299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight4Corner2 : MinorBoxPowers := ⟨⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(13096670871746,13101266122254),(13096670871746,13101266122254)⟩,⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(13383522873028,13398030669198),(13383522873028,13398030669198)⟩,⟨(139465543523026,139558218723347),(139612536409734,139705346384897)⟩⟩
private theorem minor300Cell19Weight4Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (182993323/2000000000 : ℝ)≤minorWeight p (360299/300000 : ℝ) (327499/300000 : ℝ) (360299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (360299/300000:ℚ))
    (RatInterval.point_contains (327499/300000:ℚ)) (RatInterval.point_contains (360299/300000:ℚ))
  have h0 : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight4Corner2.range
    (RatInterval.point (360299/300000:ℚ)) (RatInterval.point (327499/300000:ℚ))
    (RatInterval.point (360299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight4Corner3 : MinorBoxPowers := ⟨⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(17565907159125,17578780781991),(17565907159125,17578780781991)⟩,⟨(14831120312110,14852867007214),(14831120312110,14852867007214)⟩,⟨(161782272847996,161895835078049),(161980908883327,162094660682419)⟩⟩
private theorem minor300Cell19Weight4Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (182993323/2000000000 : ℝ)≤minorWeight p (360299/300000 : ℝ) (360299/300000 : ℝ) (360299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (360299/300000:ℚ))
    (RatInterval.point_contains (360299/300000:ℚ)) (RatInterval.point_contains (360299/300000:ℚ))
  have h0 : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight4Corner3.range
    (RatInterval.point (360299/300000:ℚ)) (RatInterval.point (360299/300000:ℚ))
    (RatInterval.point (360299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight4 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (182993323/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight4Corner0Sound p hp) (minor300Cell19Weight4Corner1Sound p hp) (minor300Cell19Weight4Corner2Sound p hp) (minor300Cell19Weight4Corner3Sound p hp)

private def minor300Cell19Weight5Corner0 : MinorBoxPowers := ⟨⟨(5272141455248,5276526333889),(5272141455248,5276526333889)⟩,⟨(9104517636810,9105626969958),(9104517636810,9105626969958)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(7730870778143,7738243345564),(7730870778143,7738243345564)⟩,⟨(47424922294293,47443534245141),(47446215612272,47464841290571)⟩⟩
private theorem minor300Cell19Weight5Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (768693287/5000000000 : ℝ)≤minorWeight p (243701/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (243701/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((768693287/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight5Corner0.range
    (RatInterval.point (243701/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight5Corner1 : MinorBoxPowers := ⟨⟨(5272141455248,5276526333889),(5272141455248,5276526333889)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(8248579105994,8254463483700),(8248579105994,8254463483700)⟩,⟨(53359767882960,53382295584905),(53382707764381,53405250937508)⟩⟩
private theorem minor300Cell19Weight5Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (768693287/5000000000 : ℝ)≤minorWeight p (243701/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (243701/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((768693287/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight5Corner1.range
    (RatInterval.point (243701/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight5Corner2 : MinorBoxPowers := ⟨⟨(7105913730352,7109067404505),(7105913730352,7109067404505)⟩,⟨(9104517636810,9105626969958),(9104517636810,9105626969958)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(8583889098501,8588745074335),(8583889098501,8588745074335)⟩,⟨(53315195938664,53337693587383),(53333469413536,53355979382252)⟩⟩
private theorem minor300Cell19Weight5Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (768693287/5000000000 : ℝ)≤minorWeight p (268501/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (268501/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((768693287/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight5Corner2.range
    (RatInterval.point (268501/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight5Corner3 : MinorBoxPowers := ⟨⟨(7105913730352,7109067404505),(7105913730352,7109067404505)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(9158720964040,9161702394322),(9158720964040,9161702394322)⟩,⟨(59526783458747,59553556622162),(59546524699554,59573311721300)⟩⟩
private theorem minor300Cell19Weight5Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (768693287/5000000000 : ℝ)≤minorWeight p (268501/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (268501/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((768693287/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight5Corner3.range
    (RatInterval.point (268501/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight5 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (768693287/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight5Corner0Sound p hp) (minor300Cell19Weight5Corner1Sound p hp) (minor300Cell19Weight5Corner2Sound p hp) (minor300Cell19Weight5Corner3Sound p hp)

private def minor300Cell19Weight6Corner0 : MinorBoxPowers := ⟨⟨(9104517636810,9105626969958),(9104517636810,9105626969958)⟩,⟨(9104517636810,9105626969958),(9104517636810,9105626969958)⟩,⟨(7105913730352,7109067404505),(7105913730352,7109067404505)⟩,⟨(9363257044752,9365538901870),(9363257044752,9365538901870)⟩,⟨(47382419033779,47401003590688),(47399262222767,47417857634195)⟩⟩
private theorem minor300Cell19Weight6Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1788850159/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (268501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (268501/300000:ℚ))
  have h0 : (((1788850159/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (268501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight6Corner1 : MinorBoxPowers := ⟨⟨(9104517636810,9105626969958),(9104517636810,9105626969958)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(7105913730352,7109067404505),(7105913730352,7109067404505)⟩,⟨(9990280350015,9990316331286),(9990280350015,9990316331286)⟩,⟨(53315195938664,53337693587383),(53333469413536,53355979382252)⟩⟩
private theorem minor300Cell19Weight6Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1788850159/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (268501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (268501/300000:ℚ))
  have h0 : (((1788850159/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (268501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight6Corner2 : MinorBoxPowers := ⟨⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(9104517636810,9105626969958),(9104517636810,9105626969958)⟩,⟨(7105913730352,7109067404505),(7105913730352,7109067404505)⟩,⟨(9990280350015,9990316331286),(9990280350015,9990316331286)⟩,⟨(53315195938664,53337693587383),(53333469413536,53355979382252)⟩⟩
private theorem minor300Cell19Weight6Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1788850159/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (268501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (268501/300000:ℚ))
  have h0 : (((1788850159/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (268501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight6Corner3 : MinorBoxPowers := ⟨⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(10951845366548,10953140336831),(10951845366548,10953140336831)⟩,⟨(7105913730352,7109067404505),(7105913730352,7109067404505)⟩,⟨(10656772818402,10659293127905),(10656772818402,10659293127905)⟩,⟨(59526783458747,59553556622162),(59546524699554,59573311721300)⟩⟩
private theorem minor300Cell19Weight6Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1788850159/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (268501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (268501/300000:ℚ))
  have h0 : (((1788850159/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (268501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight6 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1788850159/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight6Corner0Sound p hp) (minor300Cell19Weight6Corner1Sound p hp) (minor300Cell19Weight6Corner2Sound p hp) (minor300Cell19Weight6Corner3Sound p hp)

private theorem minor300Cell19Weight7First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (65299/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (65299/300000 : ℝ)
  have h2 : (⟨(65299/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (65299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(857174511/2500000000000:ℚ), (91839076549/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22499/300000:ℚ) (3428698044,3464408314)) (right:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19196326585431/2500000000000:ℚ), (76989115141757/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) (right:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9598591879971/1250000000000:ℚ), (38540477109153/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8262467890279/1000000000000:ℚ), (83247430555771/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(91280634301/10000000000000:ℚ), (91839076549/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) (right:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(37205986541/1000000000000:ℚ), (585474113/15625000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8224997547047/1000000000000:ℚ), (82875370690361/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8224997547047/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight7Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((65299/300000 : ℝ)^p+(97/50 : ℝ)^p) (65299/300000 : ℝ) := by
  let v0 : ℝ := (65299/300000 : ℝ)
  have h0 : (⟨(65299/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (65299/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(91280634301/10000000000000:ℚ), (91839076549/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) (right:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(19196326585431/2500000000000:ℚ), (76989115141757/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) (right:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3075063479041/400000000000:ℚ), (38540477109153/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41359603793101/5000000000000:ℚ), (83247430555771/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(37205986541/1000000000000:ℚ), (585474113/15625000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(41172252076941/5000000000000:ℚ), (82875370690361/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (41172252076941/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight7Data : MinorBoxPowers := ⟨⟨(91280634301,91839076549),(91280634301,91839076549)⟩,⟨(91280634301,91839076549),(91280634301,91839076549)⟩,⟨(76785306341724,76989115141757),(76785306341724,76989115141757)⟩,⟨(371207032754,375762912542),(371207032754,375762912542)⟩,⟨(305127882662750,305390905237815),(306489792216375,306754333135957)⟩⟩

theorem minor300Cell19Weight7 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(3078733/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight7First p hp y hy)
  have boundY : minorWeight p (65299/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (65299/300000 : ℝ) (65299/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (65299/300000 : ℝ) y,minorWeight_swap p (65299/300000 : ℝ) (65299/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(65299/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (65299/300000:ℚ)) (RatInterval.point_contains (65299/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor300Cell19Weight7Data.range (RatInterval.point (65299/300000:ℚ)) (RatInterval.point (65299/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((3078733/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight8First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(22499/300000 : ℝ)^p) (65299/300000 : ℝ) := by
  let v0 : ℝ := (22499/300000 : ℝ)
  have h0 : (⟨(22499/300000:ℚ), (22499/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22499/300000:ℚ)
  let v2 : ℝ := (65299/300000 : ℝ)
  have h2 : (⟨(65299/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (65299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(19196326585431/2500000000000:ℚ), (46310667747317/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) (right:=powerIntervalFromScaled (103/50:ℚ) (92353970160690,92621335494634)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(857174511/2500000000000:ℚ), (1732204157/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22499/300000:ℚ) (3428698044,3464408314)) (right:=powerIntervalFromScaled (22499/300000:ℚ) (3428698044,3464408314)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9598591879971/1250000000000:ℚ), (23156199975737/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8262467890279/1000000000000:ℚ), (6252173993449/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(91280634301/10000000000000:ℚ), (91839076549/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) (right:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(37205986541/1000000000000:ℚ), (585474113/15625000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8224997547047/1000000000000:ℚ), (49831362014887/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8224997547047/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight8Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((65299/300000 : ℝ)^p+(22499/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (65299/300000 : ℝ)
  have h0 : (⟨(65299/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (65299/300000:ℚ)
  let v2 : ℝ := (22499/300000 : ℝ)
  have h2 : (⟨(22499/300000:ℚ), (22499/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22499/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(91280634301/10000000000000:ℚ), (91839076549/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) (right:=powerIntervalFromScaled (65299/300000:ℚ) (91280634301,91839076549)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(857174511/2500000000000:ℚ), (1732204157/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22499/300000:ℚ) (3428698044,3464408314)) (right:=powerIntervalFromScaled (22499/300000:ℚ) (3428698044,3464408314)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(18941866469/2000000000000:ℚ), (95303484863/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(101907241603/10000000000000:ℚ), (102927763653/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(19196326585431/2500000000000:ℚ), (76989115141757/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) (right:=powerIntervalFromScaled (97/50:ℚ) (76785306341724,76989115141757)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(312976908648867/10000000000000:ℚ), (314115589778369/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-157006841268383/5000000000000:ℚ), (-156436990442607/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-156436990442607/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight8Data : MinorBoxPowers := ⟨⟨(91280634301,91839076549),(91280634301,91839076549)⟩,⟨(76785306341724,76989115141757),(76785306341724,76989115141757)⟩,⟨(3428698044,3464408314),(3428698044,3464408314)⟩,⟨(3941249840052,3954864587835),(3941249840052,3954864587835)⟩,⟨(304544778728743,304807151690576),(305902165902471,306166051510665)⟩⟩

theorem minor300Cell19Weight8 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(22499/300000 : ℝ)^p) : minorWeight p x y z≤(64930757/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(22499/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight8First p hp y hy)
  have boundY : minorWeight p (65299/300000 : ℝ) y (22499/300000 : ℝ)≤minorWeight p (65299/300000 : ℝ) (97/50 : ℝ) (22499/300000 : ℝ) := by
    rw [minorWeight_swap p (65299/300000 : ℝ) y,minorWeight_swap p (65299/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(65299/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (65299/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (22499/300000:ℚ))
  have exactUpper : ((minor300Cell19Weight8Data.range (RatInterval.point (65299/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (22499/300000:ℚ))).hi:ℝ)≤
      (((64930757/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight9Corner0 : MinorBoxPowers := ⟨⟨(11449788070680,11451804038086),(11449788070680,11451804038086)⟩,⟨(11449788070680,11451804038086),(11449788070680,11451804038086)⟩,⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(10993482156620,10997353748415),(10993482156620,10997353748415)⟩,⟨(113518816817548,113588356122085),(113614772972948,113684395271659)⟩⟩
private theorem minor300Cell19Weight9Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (407920919/5000000000 : ℝ)≤minorWeight p (313499/300000 : ℝ) (313499/300000 : ℝ) (374299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (313499/300000:ℚ))
    (RatInterval.point_contains (313499/300000:ℚ)) (RatInterval.point_contains (374299/300000:ℚ))
  have h0 : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight9Corner0.range
    (RatInterval.point (313499/300000:ℚ)) (RatInterval.point (313499/300000:ℚ))
    (RatInterval.point (374299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight9Corner1 : MinorBoxPowers := ⟨⟨(11449788070680,11451804038086),(11449788070680,11451804038086)⟩,⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(13303577788290,13317702301530),(13303577788290,13317702301530)⟩,⟨(152908483737370,153013641167111),(153094479725844,153199812013889)⟩⟩
private theorem minor300Cell19Weight9Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (407920919/5000000000 : ℝ)≤minorWeight p (313499/300000 : ℝ) (374299/300000 : ℝ) (374299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (313499/300000:ℚ))
    (RatInterval.point_contains (374299/300000:ℚ)) (RatInterval.point_contains (374299/300000:ℚ))
  have h0 : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight9Corner1.range
    (RatInterval.point (313499/300000:ℚ)) (RatInterval.point (374299/300000:ℚ))
    (RatInterval.point (374299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight9Corner2 : MinorBoxPowers := ⟨⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(11449788070680,11451804038086),(11449788070680,11451804038086)⟩,⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(13303577788290,13317702301530),(13303577788290,13317702301530)⟩,⟨(152908483737370,153013641167111),(153094479725844,153199812013889)⟩⟩
private theorem minor300Cell19Weight9Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (407920919/5000000000 : ℝ)≤minorWeight p (374299/300000 : ℝ) (313499/300000 : ℝ) (374299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (374299/300000:ℚ))
    (RatInterval.point_contains (313499/300000:ℚ)) (RatInterval.point_contains (374299/300000:ℚ))
  have h0 : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight9Corner2.range
    (RatInterval.point (374299/300000:ℚ)) (RatInterval.point (313499/300000:ℚ))
    (RatInterval.point (374299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight9Corner3 : MinorBoxPowers := ⟨⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(19751297914899,19768787327401),(19751297914899,19768787327401)⟩,⟨(16099101217214,16127624758615),(16099101217214,16127624758615)⟩,⟨(196890805425104,197038766544421),(197182900529784,197331154895597)⟩⟩
private theorem minor300Cell19Weight9Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (407920919/5000000000 : ℝ)≤minorWeight p (374299/300000 : ℝ) (374299/300000 : ℝ) (374299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (374299/300000:ℚ))
    (RatInterval.point_contains (374299/300000:ℚ)) (RatInterval.point_contains (374299/300000:ℚ))
  have h0 : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight9Corner3.range
    (RatInterval.point (374299/300000:ℚ)) (RatInterval.point (374299/300000:ℚ))
    (RatInterval.point (374299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight9 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (407920919/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight9Corner0Sound p hp) (minor300Cell19Weight9Corner1Sound p hp) (minor300Cell19Weight9Corner2Sound p hp) (minor300Cell19Weight9Corner3Sound p hp)

private def minor300Cell19Weight10Corner0 : MinorBoxPowers := ⟨⟨(4946039607005,4950563754838),(4946039607005,4950563754838)⟩,⟨(8677814943913,8679413334214),(8677814943913,8679413334214)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(7433532828066,7441702743672),(7433532828066,7441702743672)⟩,⟨(46628722973825,46646823368550),(46654075704849,46672192336090)⟩⟩
private theorem minor300Cell19Weight10Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1471056931/10000000000 : ℝ)≤minorWeight p (79567/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (79567/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1471056931/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight10Corner0.range
    (RatInterval.point (79567/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight10Corner1 : MinorBoxPowers := ⟨⟨(4946039607005,4950563754838),(4946039607005,4950563754838)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(8192891738137,8198942090491),(8192891738137,8198942090491)⟩,⟨(55581488845281,55605526314752),(55610097419207,55634154477643)⟩⟩
private theorem minor300Cell19Weight10Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1471056931/10000000000 : ℝ)≤minorWeight p (79567/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (79567/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1471056931/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight10Corner1.range
    (RatInterval.point (79567/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight10Corner2 : MinorBoxPowers := ⟨⟨(7521422842122,7524205597168),(7521422842122,7524205597168)⟩,⟨(8677814943913,8679413334214),(8677814943913,8679413334214)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(8610498953276,8615271219628),(8610498953276,8615271219628)⟩,⟨(54925447236973,54949036522347),(54946734052680,54970337849543)⟩⟩
private theorem minor300Cell19Weight10Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1471056931/10000000000 : ℝ)≤minorWeight p (91167/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (91167/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1471056931/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight10Corner2.range
    (RatInterval.point (91167/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight10Corner3 : MinorBoxPowers := ⟨⟨(7521422842122,7524205597168),(7521422842122,7524205597168)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(9490088678855,9491928427760),(9490088678855,9491928427760)⟩,⟨(64457552923140,64487837423619),(64481740186147,64512042151745)⟩⟩
private theorem minor300Cell19Weight10Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1471056931/10000000000 : ℝ)≤minorWeight p (91167/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (91167/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1471056931/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight10Corner3.range
    (RatInterval.point (91167/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight10 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1471056931/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight10Corner0Sound p hp) (minor300Cell19Weight10Corner1Sound p hp) (minor300Cell19Weight10Corner2Sound p hp) (minor300Cell19Weight10Corner3Sound p hp)

private def minor300Cell19Weight11Corner0 : MinorBoxPowers := ⟨⟨(8677814943913,8679413334214),(8677814943913,8679413334214)⟩,⟨(8677814943913,8679413334214),(8677814943913,8679413334214)⟩,⟨(7521422842122,7524205597168),(7521422842122,7524205597168)⟩,⟨(9053307728809,9056643142631),(9053307728809,9056643142631)⟩,⟨(46017667338037,46035377453868),(46036194883167,46053916802519)⟩⟩
private theorem minor300Cell19Weight11Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (85205469/500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (91167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (91167/100000:ℚ))
  have h0 : (((85205469/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (91167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight11Corner1 : MinorBoxPowers := ⟨⟨(8677814943913,8679413334214),(8677814943913,8679413334214)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(7521422842122,7524205597168),(7521422842122,7524205597168)⟩,⟨(9978131772570,9978212677712),(9978131772570,9978212677712)⟩,⟨(54925447236973,54949036522347),(54946734052680,54970337849543)⟩⟩
private theorem minor300Cell19Weight11Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (85205469/500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (91167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (91167/100000:ℚ))
  have h0 : (((85205469/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (91167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight11Corner2 : MinorBoxPowers := ⟨⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(8677814943913,8679413334214),(8677814943913,8679413334214)⟩,⟨(7521422842122,7524205597168),(7521422842122,7524205597168)⟩,⟨(9978131772570,9978212677712),(9978131772570,9978212677712)⟩,⟨(54925447236973,54949036522347),(54946734052680,54970337849543)⟩⟩
private theorem minor300Cell19Weight11Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (85205469/500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (91167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (91167/100000:ℚ))
  have h0 : (((85205469/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (91167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight11Corner3 : MinorBoxPowers := ⟨⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(11449900414466,11451916547770),(11449900414466,11451916547770)⟩,⟨(7521422842122,7524205597168),(7521422842122,7524205597168)⟩,⟨(10993557621030,10997429520038),(10993557621030,10997429520038)⟩,⟨(64457552923140,64487837423619),(64481740186147,64512042151745)⟩⟩
private theorem minor300Cell19Weight11Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (85205469/500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (91167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (91167/100000:ℚ))
  have h0 : (((85205469/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (91167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight11 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (85205469/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight11Corner0Sound p hp) (minor300Cell19Weight11Corner1Sound p hp) (minor300Cell19Weight11Corner2Sound p hp) (minor300Cell19Weight11Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell19Weight12First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (24933/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (24933/100000 : ℝ)
  have h2 : (⟨(24933/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24933/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(632862207/10000000000000:ℚ), (2789385067/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4333/100000:ℚ) (632862207,640858293)) (right:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(73191161238309/10000000000000:ℚ), (36690427793483/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) (right:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18297948525129/2500000000000:ℚ), (18380081210079/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15750874090431/2000000000000:ℚ), (39700975413771/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(13869652307/1000000000000:ℚ), (2789385067/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) (right:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(565327028033/10000000000000:ℚ), (142258638417/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78185335898487/10000000000000:ℚ), (78836623799509/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78185335898487/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight12Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((24933/100000 : ℝ)^p+(191/100 : ℝ)^p) (24933/100000 : ℝ) := by
  let v0 : ℝ := (24933/100000 : ℝ)
  have h0 : (⟨(24933/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24933/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(13869652307/1000000000000:ℚ), (2789385067/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) (right:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(73191161238309/10000000000000:ℚ), (36690427793483/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) (right:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73329857761379/10000000000000:ℚ), (18380081210079/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(78902926951243/10000000000000:ℚ), (39700975413771/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(565327028033/10000000000000:ℚ), (142258638417/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(3133355695903/400000000000:ℚ), (78836623799509/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3133355695903/400000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight12Data : MinorBoxPowers := ⟨⟨(138696523070,139469253350),(138696523070,139469253350)⟩,⟨(138696523070,139469253350),(138696523070,139469253350)⟩,⟨(73191161238309,73380855586966),(73191161238309,73380855586966)⟩,⟨(497774907103,503336939030),(497774907103,503336939030)⟩,⟨(282251027764165,282488780652101),(283482665732266,283721767491330)⟩⟩

theorem minor300Cell19Weight12 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(8916477/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight12First p hp y hy)
  have boundY : minorWeight p (24933/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (24933/100000 : ℝ) (24933/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (24933/100000 : ℝ) y,minorWeight_swap p (24933/100000 : ℝ) (24933/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(24933/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (24933/100000:ℚ)) (RatInterval.point_contains (24933/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor300Cell19Weight12Data.range (RatInterval.point (24933/100000:ℚ)) (RatInterval.point (24933/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((8916477/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight13First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4333/100000 : ℝ)^p) (24933/100000 : ℝ) := by
  let v0 : ℝ := (4333/100000 : ℝ)
  have h0 : (⟨(4333/100000:ℚ), (4333/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4333/100000:ℚ)
  let v2 : ℝ := (24933/100000 : ℝ)
  have h2 : (⟨(24933/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24933/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(73191161238309/10000000000000:ℚ), (48419529559981/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) (right:=powerIntervalFromScaled (209/100:ℚ) (96553934595388,96839059119962)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(632862207/10000000000000:ℚ), (640858293/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4333/100000:ℚ) (632862207,640858293)) (right:=powerIntervalFromScaled (4333/100000:ℚ) (632862207,640858293)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18297948525129/2500000000000:ℚ), (19367939995651/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15750874090431/2000000000000:ℚ), (26146718994129/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(13869652307/1000000000000:ℚ), (2789385067/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) (right:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(565327028033/10000000000000:ℚ), (142258638417/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78185335898487/10000000000000:ℚ), (104021548948483/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78185335898487/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight13Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((24933/100000 : ℝ)^p+(4333/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (24933/100000 : ℝ)
  have h0 : (⟨(24933/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24933/100000:ℚ)
  let v2 : ℝ := (4333/100000 : ℝ)
  have h2 : (⟨(4333/100000:ℚ), (4333/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4333/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(13869652307/1000000000000:ℚ), (2789385067/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) (right:=powerIntervalFromScaled (24933/100000:ℚ) (138696523070,139469253350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(632862207/10000000000000:ℚ), (640858293/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4333/100000:ℚ) (632862207,640858293)) (right:=powerIntervalFromScaled (4333/100000:ℚ) (632862207,640858293)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(139329385277/10000000000000:ℚ), (140110111643/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(74959209279/5000000000000:ℚ), (6052756823/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(73191161238309/10000000000000:ℚ), (36690427793483/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) (right:=powerIntervalFromScaled (191/100:ℚ) (73191161238309,73380855586966)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(298327173207347/10000000000000:ℚ), (149696945397411/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-37405496547033/1250000000000:ℚ), (-74543963571693/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-74543963571693/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight13Data : MinorBoxPowers := ⟨⟨(138696523070,139469253350),(138696523070,139469253350)⟩,⟨(73191161238309,73380855586966),(73191161238309,73380855586966)⟩,⟨(632862207,640858293),(632862207,640858293)⟩,⟨(4487790104503,4501127395967),(4487790104503,4501127395967)⟩,⟨(281363202709445,281599984105769),(282588356988437,282826479179585)⟩⟩

theorem minor300Cell19Weight13 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4333/100000 : ℝ)^p) : minorWeight p x y z≤(9998481/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4333/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight13First p hp y hy)
  have boundY : minorWeight p (24933/100000 : ℝ) y (4333/100000 : ℝ)≤minorWeight p (24933/100000 : ℝ) (191/100 : ℝ) (4333/100000 : ℝ) := by
    rw [minorWeight_swap p (24933/100000 : ℝ) y,minorWeight_swap p (24933/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(24933/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (24933/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (4333/100000:ℚ))
  have exactUpper : ((minor300Cell19Weight13Data.range (RatInterval.point (24933/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (4333/100000:ℚ))).hi:ℝ)≤
      (((9998481/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight14Corner0 : MinorBoxPowers := ⟨⟨(9948653280337,9948719793120),(9948653280337,9948719793120)⟩,⟨(9948653280337,9948719793120),(9948653280337,9948719793120)⟩,⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(9963962936225,9964096166941),(9963962936225,9964096166941)⟩,⟨(110678363674616,110745455565278),(110779717657709,110846896564146)⟩⟩
private theorem minor300Cell19Weight14Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (73052583/1000000000 : ℝ)≤minorWeight p (99833/100000 : ℝ) (99833/100000 : ℝ) (129433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (99833/100000:ℚ))
    (RatInterval.point_contains (99833/100000:ℚ)) (RatInterval.point_contains (129433/100000:ℚ))
  have h0 : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight14Corner0.range
    (RatInterval.point (99833/100000:ℚ)) (RatInterval.point (99833/100000:ℚ))
    (RatInterval.point (129433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight14Corner1 : MinorBoxPowers := ⟨⟨(9948653280337,9948719793120),(9948653280337,9948719793120)⟩,⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(13175872812166,13189388793121),(13175872812166,13189388793121)⟩,⟨(169449701269985,169570624888736),(169689341929847,169810497056042)⟩⟩
private theorem minor300Cell19Weight14Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (73052583/1000000000 : ℝ)≤minorWeight p (99833/100000 : ℝ) (129433/100000 : ℝ) (129433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (99833/100000:ℚ))
    (RatInterval.point_contains (129433/100000:ℚ)) (RatInterval.point_contains (129433/100000:ℚ))
  have h0 : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight14Corner1.range
    (RatInterval.point (99833/100000:ℚ)) (RatInterval.point (129433/100000:ℚ))
    (RatInterval.point (129433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight14Corner2 : MinorBoxPowers := ⟨⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(9948653280337,9948719793120),(9948653280337,9948719793120)⟩,⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(13175872812166,13189388793121),(13175872812166,13189388793121)⟩,⟨(169449701269985,169570624888736),(169689341929847,169810497056042)⟩⟩
private theorem minor300Cell19Weight14Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (73052583/1000000000 : ℝ)≤minorWeight p (129433/100000 : ℝ) (99833/100000 : ℝ) (129433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (129433/100000:ℚ))
    (RatInterval.point_contains (99833/100000:ℚ)) (RatInterval.point_contains (129433/100000:ℚ))
  have h0 : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight14Corner2.range
    (RatInterval.point (129433/100000:ℚ)) (RatInterval.point (99833/100000:ℚ))
    (RatInterval.point (129433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight14Corner3 : MinorBoxPowers := ⟨⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(22113142951298,22135974891121),(22113142951298,22135974891121)⟩,⟨(17422917387973,17458914475045),(17422917387973,17458914475045)⟩,⟨(237896196127550,238086326200862),(238307744257382,238498307160453)⟩⟩
private theorem minor300Cell19Weight14Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (73052583/1000000000 : ℝ)≤minorWeight p (129433/100000 : ℝ) (129433/100000 : ℝ) (129433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (129433/100000:ℚ))
    (RatInterval.point_contains (129433/100000:ℚ)) (RatInterval.point_contains (129433/100000:ℚ))
  have h0 : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight14Corner3.range
    (RatInterval.point (129433/100000:ℚ)) (RatInterval.point (129433/100000:ℚ))
    (RatInterval.point (129433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight14 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (73052583/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight14Corner0Sound p hp) (minor300Cell19Weight14Corner1Sound p hp) (minor300Cell19Weight14Corner2Sound p hp) (minor300Cell19Weight14Corner3Sound p hp)

private def minor300Cell19Weight15Corner0 : MinorBoxPowers := ⟨⟨(4633840631426,4638471964889),(4633840631426,4638471964889)⟩,⟨(8264827414297,8266873225592),(8264827414297,8266873225592)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(7142340376870,7151248579395),(7142340376870,7151248579395)⟩,⟨(45970074853813,45987754658069),(45999393594794,46017092070639)⟩⟩
private theorem minor300Cell19Weight15Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1400853859/10000000000 : ℝ)≤minorWeight p (233701/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (233701/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1400853859/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight15Corner0.range
    (RatInterval.point (233701/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight15Corner1 : MinorBoxPowers := ⟨⟨(4633840631426,4638471964889),(4633840631426,4638471964889)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(8131914350493,8138144840695),(8131914350493,8138144840695)⟩,⟨(57989253504049,58014952439881),(58023974928015,58049698010221)⟩⟩
private theorem minor300Cell19Weight15Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1400853859/10000000000 : ℝ)≤minorWeight p (233701/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (233701/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1400853859/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight15Corner1.range
    (RatInterval.point (233701/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight15Corner2 : MinorBoxPowers := ⟨⟨(7953036084078,7955402013214),(7953036084078,7955402013214)⟩,⟨(8264827414297,8266873225592),(8264827414297,8266873225592)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(8631773313027,8636478435890),(8631773313027,8636478435890)⟩,⟨(56706140284384,56730950607253),(56730409530640,56755236593606)⟩⟩
private theorem minor300Cell19Weight15Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1400853859/10000000000 : ℝ)≤minorWeight p (278501/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (278501/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1400853859/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight15Corner2.range
    (RatInterval.point (278501/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight15Corner3 : MinorBoxPowers := ⟨⟨(7953036084078,7955402013214),(7953036084078,7955402013214)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(9827708786005,9828341393044),(9827708786005,9828341393044)⟩,⟨(69714481383288,69748614217491),(69743577591887,69777732011466)⟩⟩
private theorem minor300Cell19Weight15Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1400853859/10000000000 : ℝ)≤minorWeight p (278501/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (278501/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1400853859/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight15Corner3.range
    (RatInterval.point (278501/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight15 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1400853859/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight15Corner0Sound p hp) (minor300Cell19Weight15Corner1Sound p hp) (minor300Cell19Weight15Corner2Sound p hp) (minor300Cell19Weight15Corner3Sound p hp)

private def minor300Cell19Weight16Corner0 : MinorBoxPowers := ⟨⟨(8264827414297,8266873225592),(8264827414297,8266873225592)⟩,⟨(8264827414297,8266873225592),(8264827414297,8266873225592)⟩,⟨(7953036084078,7955402013214),(7953036084078,7955402013214)⟩,⟨(8748954617643,8753286450486),(8748954617643,8753286450486)⟩,⟨(44802386749232,44819326780089),(44822180954509,44839133462320)⟩⟩
private theorem minor300Cell19Weight16Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (162458101/1000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (278501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (278501/300000:ℚ))
  have h0 : (((162458101/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (278501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight16Corner1 : MinorBoxPowers := ⟨⟨(8264827414297,8266873225592),(8264827414297,8266873225592)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(7953036084078,7955402013214),(7953036084078,7955402013214)⟩,⟨(9961125604910,9961269304972),(9961125604910,9961269304972)⟩,⟨(56706140284384,56730950607253),(56730409530640,56755236593606)⟩⟩
private theorem minor300Cell19Weight16Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (162458101/1000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (278501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (278501/300000:ℚ))
  have h0 : (((162458101/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (278501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight16Corner2 : MinorBoxPowers := ⟨⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(8264827414297,8266873225592),(8264827414297,8266873225592)⟩,⟨(7953036084078,7955402013214),(7953036084078,7955402013214)⟩,⟨(9961125604910,9961269304972),(9961125604910,9961269304972)⟩,⟨(56706140284384,56730950607253),(56730409530640,56755236593606)⟩⟩
private theorem minor300Cell19Weight16Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (162458101/1000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (278501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (278501/300000:ℚ))
  have h0 : (((162458101/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (278501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight16Corner3 : MinorBoxPowers := ⟨⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(11963020351407,11965808964911),(11963020351407,11965808964911)⟩,⟨(7953036084078,7955402013214),(7953036084078,7955402013214)⟩,⟨(11335957840229,11341243343145),(11335957840229,11341243343145)⟩,⟨(69714481383288,69748614217491),(69743577591887,69777732011466)⟩⟩
private theorem minor300Cell19Weight16Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (162458101/1000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (278501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (278501/300000:ℚ))
  have h0 : (((162458101/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (278501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight16 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (162458101/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight16Corner0Sound p hp) (minor300Cell19Weight16Corner1Sound p hp) (minor300Cell19Weight16Corner2Sound p hp) (minor300Cell19Weight16Corner3Sound p hp)

private theorem minor300Cell19Weight17First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (84299/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (84299/300000 : ℝ)
  have h2 : (⟨(84299/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (84299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1389069/1250000000000:ℚ), (805869621/40000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3499/300000:ℚ) (11112552,11312189)) (right:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6971232131621/1000000000000:ℚ), (69888573432317/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) (right:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(34856166214381/5000000000000:ℚ), (70090040837567/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75010469693347/10000000000000:ℚ), (75697244104573/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(200447017079/10000000000000:ℚ), (805869621/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) (right:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(408511020807/5000000000000:ℚ), (41099350671/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74188482679927/10000000000000:ℚ), (74880222062959/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74188482679927/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight17Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((84299/300000 : ℝ)^p+(47/25 : ℝ)^p) (84299/300000 : ℝ) := by
  let v0 : ℝ := (84299/300000 : ℝ)
  have h0 : (⟨(84299/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (84299/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(200447017079/10000000000000:ℚ), (805869621/40000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) (right:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(6971232131621/1000000000000:ℚ), (69888573432317/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) (right:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69912768333289/10000000000000:ℚ), (70090040837567/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37613069363309/5000000000000:ℚ), (75697244104573/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(408511020807/5000000000000:ℚ), (41099350671/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37202075856599/5000000000000:ℚ), (74880222062959/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37202075856599/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight17Data : MinorBoxPowers := ⟨⟨(200447017079,201467405250),(200447017079,201467405250)⟩,⟨(200447017079,201467405250),(200447017079,201467405250)⟩,⟨(69712321316210,69888573432317),(69712321316210,69888573432317)⟩,⟨(644457857411,651035864434),(644457857411,651035864434)⟩,⟨(260995076992971,261209769620794),(262107649688333,262323538792632)⟩⟩

theorem minor300Cell19Weight17 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(12472187/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight17First p hp y hy)
  have boundY : minorWeight p (84299/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (84299/300000 : ℝ) (84299/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (84299/300000 : ℝ) y,minorWeight_swap p (84299/300000 : ℝ) (84299/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(84299/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (84299/300000:ℚ)) (RatInterval.point_contains (84299/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor300Cell19Weight17Data.range (RatInterval.point (84299/300000:ℚ)) (RatInterval.point (84299/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((12472187/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight18First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3499/300000 : ℝ)^p) (84299/300000 : ℝ) := by
  let v0 : ℝ := (3499/300000 : ℝ)
  have h0 : (⟨(3499/300000:ℚ), (3499/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3499/300000:ℚ)
  let v2 : ℝ := (84299/300000 : ℝ)
  have h2 : (⟨(84299/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (84299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6971232131621/1000000000000:ℚ), (101184607566569/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) (right:=powerIntervalFromScaled (53/25:ℚ) (100880937192578,101184607566569)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1389069/1250000000000:ℚ), (11312189/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3499/300000:ℚ) (11112552,11312189)) (right:=powerIntervalFromScaled (3499/300000:ℚ) (11112552,11312189)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(34856166214381/5000000000000:ℚ), (50592309439379/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75010469693347/10000000000000:ℚ), (109279388389059/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(200447017079/10000000000000:ℚ), (805869621/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) (right:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(408511020807/5000000000000:ℚ), (41099350671/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74188482679927/10000000000000:ℚ), (21692473269489/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74188482679927/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight18Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((84299/300000 : ℝ)^p+(3499/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (84299/300000 : ℝ)
  have h0 : (⟨(84299/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (84299/300000:ℚ)
  let v2 : ℝ := (3499/300000 : ℝ)
  have h2 : (⟨(3499/300000:ℚ), (3499/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3499/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(200447017079/10000000000000:ℚ), (805869621/40000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) (right:=powerIntervalFromScaled (84299/300000:ℚ) (200447017079,201467405250)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1389069/1250000000000:ℚ), (11312189/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3499/300000:ℚ) (11112552,11312189)) (right:=powerIntervalFromScaled (3499/300000:ℚ) (11112552,11312189)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(200458129631/10000000000000:ℚ), (201478717439/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(107846473741/5000000000000:ℚ), (43519402967/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6971232131621/1000000000000:ℚ), (69888573432317/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) (right:=powerIntervalFromScaled (47/25:ℚ) (69712321316210,69888573432317)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(284147421684871/10000000000000:ℚ), (142572689801927/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-71232421664093/2500000000000:ℚ), (-70982456167509/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-70982456167509/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight18Data : MinorBoxPowers := ⟨⟨(200447017079,201467405250),(200447017079,201467405250)⟩,⟨(69712321316210,69888573432317),(69712321316210,69888573432317)⟩,⟨(11112552,11312189),(11112552,11312189)⟩,⟨(5019815309541,5032645070691),(5019815309541,5032645070691)⟩,⟨(259746606782161,259959958212661),(260850675360746,261065212784643)⟩⟩

theorem minor300Cell19Weight18 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3499/300000 : ℝ)^p) : minorWeight p x y z≤(193752101/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3499/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight18First p hp y hy)
  have boundY : minorWeight p (84299/300000 : ℝ) y (3499/300000 : ℝ)≤minorWeight p (84299/300000 : ℝ) (47/25 : ℝ) (3499/300000 : ℝ) := by
    rw [minorWeight_swap p (84299/300000 : ℝ) y,minorWeight_swap p (84299/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(84299/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (84299/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (3499/300000:ℚ))
  have exactUpper : ((minor300Cell19Weight18Data.range (RatInterval.point (84299/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (3499/300000:ℚ))).hi:ℝ)≤
      (((193752101/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight19Corner0 : MinorBoxPowers := ⟨⟨(8584770253101,8586471715343),(8584770253101,8586471715343)⟩,⟨(8584770253101,8586471715343),(8584770253101,8586471715343)⟩,⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(8985122598115,8988684571556),(8985122598115,8988684571556)⟩,⟨(109874881119377,109941284023849),(110017293670725,110083818586164)⟩⟩
private theorem minor300Cell19Weight19Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (656696153/10000000000 : ℝ)≤minorWeight p (285499/300000 : ℝ) (285499/300000 : ℝ) (402299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (285499/300000:ℚ))
    (RatInterval.point_contains (285499/300000:ℚ)) (RatInterval.point_contains (402299/300000:ℚ))
  have h0 : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight19Corner0.range
    (RatInterval.point (285499/300000:ℚ)) (RatInterval.point (285499/300000:ℚ))
    (RatInterval.point (402299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight19Corner1 : MinorBoxPowers := ⟨⟨(8584770253101,8586471715343),(8584770253101,8586471715343)⟩,⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(13000506527289,13013194405616),(13000506527289,13013194405616)⟩,⟨(189424347123564,189564849932611),(189751123485515,189891951181293)⟩⟩
private theorem minor300Cell19Weight19Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (656696153/10000000000 : ℝ)≤minorWeight p (285499/300000 : ℝ) (402299/300000 : ℝ) (402299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (285499/300000:ℚ))
    (RatInterval.point_contains (402299/300000:ℚ)) (RatInterval.point_contains (402299/300000:ℚ))
  have h0 : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight19Corner1.range
    (RatInterval.point (285499/300000:ℚ)) (RatInterval.point (402299/300000:ℚ))
    (RatInterval.point (402299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight19Corner2 : MinorBoxPowers := ⟨⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(8584770253101,8586471715343),(8584770253101,8586471715343)⟩,⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(13000506527289,13013194405616),(13000506527289,13013194405616)⟩,⟨(189424347123564,189564849932611),(189751123485515,189891951181293)⟩⟩
private theorem minor300Cell19Weight19Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (656696153/10000000000 : ℝ)≤minorWeight p (402299/300000 : ℝ) (285499/300000 : ℝ) (402299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (402299/300000:ℚ))
    (RatInterval.point_contains (285499/300000:ℚ)) (RatInterval.point_contains (402299/300000:ℚ))
  have h0 : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight19Corner2.range
    (RatInterval.point (402299/300000:ℚ)) (RatInterval.point (285499/300000:ℚ))
    (RatInterval.point (402299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight19Corner3 : MinorBoxPowers := ⟨⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(24658553685041,24687511247324),(24658553685041,24687511247324)⟩,⟨(18802881402797,18847069340360),(18802881402797,18847069340360)⟩,⟨(285521666716674,285763004524001),(286083483928305,286325438493210)⟩⟩
private theorem minor300Cell19Weight19Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (656696153/10000000000 : ℝ)≤minorWeight p (402299/300000 : ℝ) (402299/300000 : ℝ) (402299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (402299/300000:ℚ))
    (RatInterval.point_contains (402299/300000:ℚ)) (RatInterval.point_contains (402299/300000:ℚ))
  have h0 : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight19Corner3.range
    (RatInterval.point (402299/300000:ℚ)) (RatInterval.point (402299/300000:ℚ))
    (RatInterval.point (402299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight19 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (656696153/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight19Corner0Sound p hp) (minor300Cell19Weight19Corner1Sound p hp) (minor300Cell19Weight19Corner2Sound p hp) (minor300Cell19Weight19Corner3Sound p hp)

private def minor300Cell19Weight20Corner0 : MinorBoxPowers := ⟨⟨(4335230278645,4339938587304),(4335230278645,4339938587304)⟩,⟨(7865322540486,7867775693650),(7865322540486,7867775693650)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(6857275922454,6866864388763),(6857275922454,6866864388763)⟩,⟨(45445741373196,45463088055901),(45478963668335,45496331412860)⟩⟩
private theorem minor300Cell19Weight20Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1329655717/10000000000 : ℝ)≤minorWeight p (228701/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (228701/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1329655717/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight20Corner0.range
    (RatInterval.point (228701/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight20Corner1 : MinorBoxPowers := ⟨⟨(4335230278645,4339938587304),(4335230278645,4339938587304)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(8065655991342,8072080305682),(8065655991342,8072080305682)⟩,⟨(60590857238693,60618379721207),(60632180648726,60659732326747)⟩⟩
private theorem minor300Cell19Weight20Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1329655717/10000000000 : ℝ)≤minorWeight p (228701/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (228701/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1329655717/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight20Corner1.range
    (RatInterval.point (228701/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight20Corner2 : MinorBoxPowers := ⟨⟨(8401071645758,8402972748602),(8401071645758,8402972748602)⟩,⟨(7865322540486,7867775693650),(7865322540486,7867775693650)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(8647709239923,8652363940955),(8647709239923,8652363940955)⟩,⟨(58664017343498,58690186466912),(58691245194511,58717433332028)⟩⟩
private theorem minor300Cell19Weight20Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1329655717/10000000000 : ℝ)≤minorWeight p (283501/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (283501/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1329655717/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight20Corner2.range
    (RatInterval.point (283501/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight20Corner3 : MinorBoxPowers := ⟨⟨(8401071645758,8402972748602),(8401071645758,8402972748602)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(10170956146977,10171597093533),(10170956146977,10171597093533)⟩,⟨(75313801726059,75352143453916),(75348300375187,75386668368805)⟩⟩
private theorem minor300Cell19Weight20Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1329655717/10000000000 : ℝ)≤minorWeight p (283501/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (283501/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1329655717/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight20Corner3.range
    (RatInterval.point (283501/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight20 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1329655717/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight20Corner0Sound p hp) (minor300Cell19Weight20Corner1Sound p hp) (minor300Cell19Weight20Corner2Sound p hp) (minor300Cell19Weight20Corner3Sound p hp)

private def minor300Cell19Weight21Corner0 : MinorBoxPowers := ⟨⟨(7865322540486,7867775693650),(7865322540486,7867775693650)⟩,⟨(7865322540486,7867775693650),(7865322540486,7867775693650)⟩,⟨(8401071645758,8402972748602),(8401071645758,8402972748602)⟩,⟨(8450183553318,8455455511874),(8450183553318,8455455511874)⟩,⟨(43731860360632,43748128914334),(43752524744045,43768806197228)⟩⟩
private theorem minor300Cell19Weight21Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (309974851/2000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (283501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (283501/300000:ℚ))
  have h0 : (((309974851/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (283501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight21Corner1 : MinorBoxPowers := ⟨⟨(7865322540486,7867775693650),(7865322540486,7867775693650)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(8401071645758,8402972748602),(8401071645758,8402972748602)⟩,⟨(9939263692391,9939487959695),(9939263692391,9939487959695)⟩,⟨(58664017343498,58690186466912),(58691245194511,58717433332028)⟩⟩
private theorem minor300Cell19Weight21Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (309974851/2000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (283501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (283501/300000:ℚ))
  have h0 : (((309974851/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (283501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight21Corner2 : MinorBoxPowers := ⟨⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(7865322540486,7867775693650),(7865322540486,7867775693650)⟩,⟨(8401071645758,8402972748602),(8401071645758,8402972748602)⟩,⟨(9939263692391,9939487959695),(9939263692391,9939487959695)⟩,⟨(58664017343498,58690186466912),(58691245194511,58717433332028)⟩⟩
private theorem minor300Cell19Weight21Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (309974851/2000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (283501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (283501/300000:ℚ))
  have h0 : (((309974851/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (283501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight21Corner3 : MinorBoxPowers := ⟨⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(12491437979975,12495052058933),(12491437979975,12495052058933)⟩,⟨(8401071645758,8402972748602),(8401071645758,8402972748602)⟩,⟨(11683985654251,11690747558746),(11683985654251,11690747558746)⟩,⟨(75313801726059,75352143453916),(75348300375187,75386668368805)⟩⟩
private theorem minor300Cell19Weight21Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (309974851/2000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (283501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (283501/300000:ℚ))
  have h0 : (((309974851/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (283501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight21 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (309974851/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight21Corner0Sound p hp) (minor300Cell19Weight21Corner1Sound p hp) (minor300Cell19Weight21Corner2Sound p hp) (minor300Cell19Weight21Corner3Sound p hp)

private theorem minor300Cell19Weight22First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (93799/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (93799/300000 : ℝ)
  have h2 : (⟨(93799/300000:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (93799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (139902898961/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(16586709758101/2500000000000:ℚ), (831378782013/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) (right:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16586709758101/2500000000000:ℚ), (33395054179481/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35694599399433/5000000000000:ℚ), (72133317027679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(139253789209/5000000000000:ℚ), (139902898961/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) (right:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1135196889631/10000000000000:ℚ), (570803827761/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4390474446459/625000000000:ℚ), (1109345627157/156250000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4390474446459/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight22Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((93799/300000 : ℝ)^p+(37/20 : ℝ)^p) (93799/300000 : ℝ) := by
  let v0 : ℝ := (93799/300000 : ℝ)
  have h0 : (⟨(93799/300000:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (93799/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(139253789209/5000000000000:ℚ), (139902898961/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) (right:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(16586709758101/2500000000000:ℚ), (831378782013/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) (right:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33312673305411/5000000000000:ℚ), (33395054179481/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17922218238311/2500000000000:ℚ), (72133317027679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1135196889631/10000000000000:ℚ), (570803827761/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(35273632648861/5000000000000:ℚ), (1109345627157/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (35273632648861/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight22Data : MinorBoxPowers := ⟨⟨(278507578418,279805797922),(278507578418,279805797922)⟩,⟨(278507578418,279805797922),(278507578418,279805797922)⟩,⟨(66346839032404,66510302561040),(66346839032404,66510302561040)⟩,⟨(811645191073,819229540735),(811645191073,819229540735)⟩,⟨(241296014829777,241489725890035),(242299976169484,242494747009321)⟩⟩

theorem minor300Cell19Weight22 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(16975613/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight22First p hp y hy)
  have boundY : minorWeight p (93799/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (93799/300000 : ℝ) (93799/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (93799/300000 : ℝ) y,minorWeight_swap p (93799/300000 : ℝ) (93799/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(93799/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (93799/300000:ℚ)) (RatInterval.point_contains (93799/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor300Cell19Weight22Data.range (RatInterval.point (93799/300000:ℚ)) (RatInterval.point (93799/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((16975613/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight23First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (93799/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (93799/300000 : ℝ)
  have h2 : (⟨(93799/300000:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (93799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(16586709758101/2500000000000:ℚ), (52829981776177/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) (right:=powerIntervalFromScaled (43/20:ℚ) (105336941114087,105659963552354)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16586709758101/2500000000000:ℚ), (26414990888089/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35694599399433/5000000000000:ℚ), (22822552127309/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(139253789209/5000000000000:ℚ), (139902898961/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) (right:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1135196889631/10000000000000:ℚ), (570803827761/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4390474446459/625000000000:ℚ), (56488781873457/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4390474446459/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight23Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((93799/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (93799/300000 : ℝ)
  have h0 : (⟨(93799/300000:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (93799/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(139253789209/5000000000000:ℚ), (139902898961/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) (right:=powerIntervalFromScaled (93799/300000:ℚ) (278507578418,279805797922)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(139253789209/5000000000000:ℚ), (69951449481/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(299674154377/10000000000000:ℚ), (151095130879/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(16586709758101/2500000000000:ℚ), (831378782013/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) (right:=powerIntervalFromScaled (37/20:ℚ) (66346839032404,66510302561040)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(135214857948039/5000000000000:ℚ), (67840508612261/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-271062360294667/10000000000000:ℚ), (-3376594070429/125000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-3376594070429/125000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight23Data : MinorBoxPowers := ⟨⟨(278507578418,279805797922),(278507578418,279805797922)⟩,⟨(66346839032404,66510302561040),(66346839032404,66510302561040)⟩,⟨(0,2),(0,2)⟩,⟨(5536414234737,5548550995163),(5536414234737,5548550995163)⟩,⟨(239615993578313,239807933571513),(240609302662838,240802289437924)⟩⟩

theorem minor300Cell19Weight23 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(3618127/156250000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight23First p hp y hy)
  have boundY : minorWeight p (93799/300000 : ℝ) y (0 : ℝ)≤minorWeight p (93799/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (93799/300000 : ℝ) y,minorWeight_swap p (93799/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(93799/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (93799/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight23Data.range (RatInterval.point (93799/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((3618127/156250000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell19CertifiedGain0 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 0 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 0 r j:ℝ)≤g := by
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
    have hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(248701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(248701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163879/5000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(939616167/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163879/5000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(939616167/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(248701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163879/5000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(939616167/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163879/5000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(939616167/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(248701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1828171/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(406293/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(31999/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(31999/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((579737/50000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(103072673/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(31999/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(31999/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((579737/50000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(103072673/10000000000 : ℝ) :=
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
    have hz : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1163879/5000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(939616167/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1163879/5000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(939616167/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(248701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(248701/300000:ℚ), (263501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(248701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1991407437/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1607691713/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(31999/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(31999/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((579737/50000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(103072673/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1828171/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(406293/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(31999/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(31999/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((579737/50000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(103072673/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(31999/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(31999/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((579737/50000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(103072673/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(31999/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(31999/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((579737/50000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(103072673/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(31999/300000:ℚ), (55799/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(31999/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1828171/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(406293/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(327499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((182993323/2000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(182993323/2000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(327499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((182993323/2000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(182993323/2000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(327499/300000:ℚ), (360299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(327499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((182993323/2000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((182993323/2000000000:ℚ):ℚ):ℝ)≤(182993323/2000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain1 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 1 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 1 r j:ℝ)≤g := by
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
    have hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((276975483/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1788850159/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((276975483/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1788850159/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((276975483/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1788850159/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((276975483/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1788850159/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((13853181/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3078733/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(22499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(22499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((73041207/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(64930757/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(22499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(22499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((73041207/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(64930757/5000000000 : ℝ) :=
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
    have hz : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((276975483/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1788850159/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((276975483/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1788850159/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(243701/300000:ℚ), (268501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1904322223/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(768693287/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(22499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(22499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((73041207/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(64930757/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((13853181/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3078733/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(22499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(22499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((73041207/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(64930757/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(22499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(22499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((73041207/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(64930757/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(22499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(22499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((73041207/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(64930757/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22499/300000:ℚ), (65299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((13853181/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3078733/2500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(313499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((407920919/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(407920919/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(313499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((407920919/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(407920919/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(313499/300000:ℚ), (374299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(313499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((407920919/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((407920919/5000000000:ℚ):ℚ):ℝ)≤(407920919/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain2 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 2 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 2 r j:ℝ)≤g := by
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
    have hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(79567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((455540339/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((455540339/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(79567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((455540339/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((455540339/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((422167517/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(85205469/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((422167517/2000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(85205469/500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(79567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((455540339/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((455540339/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((422167517/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(85205469/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((422167517/2000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(85205469/500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(79567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((455540339/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((455540339/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((4012091/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(8916477/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4333/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4333/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((35991627/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(9998481/625000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4333/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4333/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((35991627/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(9998481/625000000 : ℝ) :=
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
    have hz : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((422167517/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(85205469/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((422167517/2000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(85205469/500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(79567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((455540339/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((455540339/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(79567/100000:ℚ), (91167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(79567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((455540339/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((455540339/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1471056931/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4333/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4333/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((35991627/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(9998481/625000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((4012091/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(8916477/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4333/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4333/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((35991627/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(9998481/625000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4333/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4333/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((35991627/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(9998481/625000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(4333/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(4333/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((35991627/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(9998481/625000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(4333/100000:ℚ), (24933/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(4333/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((4012091/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(8916477/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(99833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((73052583/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(73052583/1000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(99833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((73052583/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(73052583/1000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(99833/100000:ℚ), (129433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(99833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((73052583/1000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((73052583/1000000000:ℚ):ℚ):ℝ)≤(73052583/1000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell19Weight24Corner0 : MinorBoxPowers := ⟨⟨(7353137669350,7356074334618),(7353137669350,7356074334618)⟩,⟨(7353137669350,7356074334618),(7353137669350,7356074334618)⟩,⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(8060416361741,8066855917909),(8060416361741,8066855917909)⟩,⟨(111077936566041,111145371638968),(111262700753658,111330294638200)⟩⟩
private theorem minor300Cell19Weight24Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592483659/10000000000 : ℝ)≤minorWeight p (271499/300000 : ℝ) (271499/300000 : ℝ) (416299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (271499/300000:ℚ))
    (RatInterval.point_contains (271499/300000:ℚ)) (RatInterval.point_contains (416299/300000:ℚ))
  have h0 : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight24Corner0.range
    (RatInterval.point (271499/300000:ℚ)) (RatInterval.point (271499/300000:ℚ))
    (RatInterval.point (416299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight24Corner1 : MinorBoxPowers := ⟨⟨(7353137669350,7356074334618),(7353137669350,7356074334618)⟩,⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(12777616683482,12789264813726),(12777616683482,12789264813726)⟩,⟨(213229976092946,213394504258619),(213659944176108,213824912683044)⟩⟩
private theorem minor300Cell19Weight24Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592483659/10000000000 : ℝ)≤minorWeight p (271499/300000 : ℝ) (416299/300000 : ℝ) (416299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (271499/300000:ℚ))
    (RatInterval.point_contains (416299/300000:ℚ)) (RatInterval.point_contains (416299/300000:ℚ))
  have h0 : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight24Corner1.range
    (RatInterval.point (271499/300000:ℚ)) (RatInterval.point (416299/300000:ℚ))
    (RatInterval.point (416299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight24Corner2 : MinorBoxPowers := ⟨⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(7353137669350,7356074334618),(7353137669350,7356074334618)⟩,⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(12777616683482,12789264813726),(12777616683482,12789264813726)⟩,⟨(213229976092946,213394504258619),(213659944176108,213824912683044)⟩⟩
private theorem minor300Cell19Weight24Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592483659/10000000000 : ℝ)≤minorWeight p (416299/300000 : ℝ) (271499/300000 : ℝ) (416299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (416299/300000:ℚ))
    (RatInterval.point_contains (271499/300000:ℚ)) (RatInterval.point_contains (416299/300000:ℚ))
  have h0 : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight24Corner2.range
    (RatInterval.point (416299/300000:ℚ)) (RatInterval.point (271499/300000:ℚ))
    (RatInterval.point (416299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight24Corner3 : MinorBoxPowers := ⟨⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(27394661053955,27430584883035),(27394661053955,27430584883035)⟩,⟨(20239296421248,20292412591977),(20239296421248,20292412591977)⟩,⟨(340548771737964,340851763730570),(341297075008541,341600921784487)⟩⟩
private theorem minor300Cell19Weight24Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592483659/10000000000 : ℝ)≤minorWeight p (416299/300000 : ℝ) (416299/300000 : ℝ) (416299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (416299/300000:ℚ))
    (RatInterval.point_contains (416299/300000:ℚ)) (RatInterval.point_contains (416299/300000:ℚ))
  have h0 : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight24Corner3.range
    (RatInterval.point (416299/300000:ℚ)) (RatInterval.point (416299/300000:ℚ))
    (RatInterval.point (416299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight24 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (592483659/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight24Corner0Sound p hp) (minor300Cell19Weight24Corner1Sound p hp) (minor300Cell19Weight24Corner2Sound p hp) (minor300Cell19Weight24Corner3Sound p hp)

private def minor300Cell19Weight25Corner0 : MinorBoxPowers := ⟨⟨(4049894836276,4054651752928),(4049894836276,4054651752928)⟩,⟨(7479068111660,7481890067892),(7479068111660,7481890067892)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(6578321702515,6588533460800),(6578321702515,6588533460800)⟩,⟨(45052951909683,45070050042645),(45090045409676,45107166977886)⟩⟩
private theorem minor300Cell19Weight25Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1259462967/10000000000 : ℝ)≤minorWeight p (74567/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (74567/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1259462967/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight25Corner0.range
    (RatInterval.point (74567/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight25Corner1 : MinorBoxPowers := ⟨⟨(4049894836276,4054651752928),(4049894836276,4054651752928)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(7994126608982,8000757909853),(7994126608982,8000757909853)⟩,⟨(63394486633083,63424005789441),(63442948355915,63472502304553)⟩⟩
private theorem minor300Cell19Weight25Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1259462967/10000000000 : ℝ)≤minorWeight p (74567/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (74567/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1259462967/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight25Corner1.range
    (RatInterval.point (74567/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight25Corner2 : MinorBoxPowers := ⟨⟨(8865848174079,8867234330924),(8865848174079,8867234330924)⟩,⟨(7479068111660,7481890067892),(7479068111660,7481890067892)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(8658304540418,8662925657527),(8658304540418,8662925657527)⟩,⟨(60806302366497,60833977141672),(60836471344705,60864167460947)⟩⟩
private theorem minor300Cell19Weight25Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1259462967/10000000000 : ℝ)≤minorWeight p (96167/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (96167/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1259462967/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight25Corner2.range
    (RatInterval.point (96167/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight25Corner3 : MinorBoxPowers := ⟨⟨(8865848174079,8867234330924),(8865848174079,8867234330924)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(10519787353178,10521769205782),(10519787353178,10521769205782)⟩,⟨(81272293718803,81315229589737),(81312720139136,81355687565702)⟩⟩
private theorem minor300Cell19Weight25Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1259462967/10000000000 : ℝ)≤minorWeight p (96167/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (96167/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1259462967/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight25Corner3.range
    (RatInterval.point (96167/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight25 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1259462967/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight25Corner0Sound p hp) (minor300Cell19Weight25Corner1Sound p hp) (minor300Cell19Weight25Corner2Sound p hp) (minor300Cell19Weight25Corner3Sound p hp)

private def minor300Cell19Weight26Corner0 : MinorBoxPowers := ⟨⟨(7479068111660,7481890067892),(7479068111660,7481890067892)⟩,⟨(7479068111660,7481890067892),(7479068111660,7481890067892)⟩,⟨(8865848174079,8867234330924),(8865848174079,8867234330924)⟩,⟨(8156980186814,8163136831825),(8156980186814,8163136831825)⟩,⟨(42801830550799,42817521112844),(42822986880147,42838690534112)⟩⟩
private theorem minor300Cell19Weight26Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (739816321/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (96167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (96167/100000:ℚ))
  have h0 : (((739816321/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (96167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight26Corner1 : MinorBoxPowers := ⟨⟨(7479068111660,7481890067892),(7479068111660,7481890067892)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(8865848174079,8867234330924),(8865848174079,8867234330924)⟩,⟨(9912548414199,9912870893807),(9912548414199,9912870893807)⟩,⟨(60806302366497,60833977141672),(60836471344705,60864167460947)⟩⟩
private theorem minor300Cell19Weight26Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (739816321/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (96167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (96167/100000:ℚ))
  have h0 : (((739816321/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (96167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight26Corner2 : MinorBoxPowers := ⟨⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(7479068111660,7481890067892),(7479068111660,7481890067892)⟩,⟨(8865848174079,8867234330924),(8865848174079,8867234330924)⟩,⟨(9912548414199,9912870893807),(9912548414199,9912870893807)⟩,⟨(60806302366497,60833977141672),(60836471344705,60864167460947)⟩⟩
private theorem minor300Cell19Weight26Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (739816321/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (96167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (96167/100000:ℚ))
  have h0 : (((739816321/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (96167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight26Corner3 : MinorBoxPowers := ⟨⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(13035386353296,13039880566119),(13035386353296,13039880566119)⟩,⟨(8865848174079,8867234330924),(8865848174079,8867234330924)⟩,⟨(12037653096070,12045954975188),(12037653096070,12045954975188)⟩,⟨(81272293718803,81315229589737),(81312720139136,81355687565702)⟩⟩
private theorem minor300Cell19Weight26Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (739816321/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (96167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (96167/100000:ℚ))
  have h0 : (((739816321/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (96167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight26 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (739816321/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight26Corner0Sound p hp) (minor300Cell19Weight26Corner1Sound p hp) (minor300Cell19Weight26Corner2Sound p hp) (minor300Cell19Weight26Corner3Sound p hp)

private theorem minor300Cell19Weight27First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (34433/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (34433/100000 : ℝ)
  have h2 : (⟨(34433/100000:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34433/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (94118432579/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(63092769204539/10000000000000:ℚ), (31622039682453/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) (right:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63092769204539/10000000000000:ℚ), (31810276547611/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67887819664083/10000000000000:ℚ), (1717754933571/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(93717907961/2500000000000:ℚ), (94118432579/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) (right:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(381994192849/2500000000000:ℚ), (153601281969/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(66351806844393/10000000000000:ℚ), (16795555142861/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (66351806844393/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight27Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((34433/100000 : ℝ)^p+(91/50 : ℝ)^p) (34433/100000 : ℝ) := by
  let v0 : ℝ := (34433/100000 : ℝ)
  have h0 : (⟨(34433/100000:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34433/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(93717907961/2500000000000:ℚ), (94118432579/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) (right:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(63092769204539/10000000000000:ℚ), (31622039682453/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) (right:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63467640836383/10000000000000:ℚ), (31810276547611/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17072795384987/2500000000000:ℚ), (1717754933571/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(381994192849/2500000000000:ℚ), (153601281969/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(33377584360129/5000000000000:ℚ), (16795555142861/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (33377584360129/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight27Data : MinorBoxPowers := ⟨⟨(374871631844,376473730316),(374871631844,376473730316)⟩,⟨(374871631844,376473730316),(374871631844,376473730316)⟩,⟨(63092769204539,63244079364906),(63092769204539,63244079364906)⟩,⟨(999690817901,1008253885358),(999690817901,1008253885358)⟩,⟨(223090295078864,223264975603125),(223995367908749,224170985897814)⟩⟩

theorem minor300Cell19Weight27 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(45194879/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight27First p hp y hy)
  have boundY : minorWeight p (34433/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (34433/100000 : ℝ) (34433/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (34433/100000 : ℝ) y,minorWeight_swap p (34433/100000 : ℝ) (34433/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(34433/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (34433/100000:ℚ)) (RatInterval.point_contains (34433/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor300Cell19Weight27Data.range (RatInterval.point (34433/100000:ℚ)) (RatInterval.point (34433/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((45194879/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight28First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (34433/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (34433/100000 : ℝ)
  have h2 : (⟨(34433/100000:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34433/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(63092769204539/10000000000000:ℚ), (430730906411/39062500000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) (right:=powerIntervalFromScaled (109/50:ℚ) (109923911634338,110267112041216)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63092769204539/10000000000000:ℚ), (55133556020609/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67887819664083/10000000000000:ℚ), (29772120251129/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(93717907961/2500000000000:ℚ), (94118432579/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) (right:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(381994192849/2500000000000:ℚ), (153601281969/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(66351806844393/10000000000000:ℚ), (734753151457/62500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (66351806844393/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight28Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((34433/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (34433/100000 : ℝ)
  have h0 : (⟨(34433/100000:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34433/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(93717907961/2500000000000:ℚ), (94118432579/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) (right:=powerIntervalFromScaled (34433/100000:ℚ) (374871631844,376473730316)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(93717907961/2500000000000:ℚ), (188236865159/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(50420234483/1250000000000:ℚ), (50823953593/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(63092769204539/10000000000000:ℚ), (31622039682453/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) (right:=powerIntervalFromScaled (91/50:ℚ) (63092769204539,63244079364906)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(2571661272777/100000000000:ℚ), (258035843808817/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-257632481932953/10000000000000:ℚ), (-64189883912239/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-64189883912239/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight28Data : MinorBoxPowers := ⟨⟨(374871631844,376473730316),(374871631844,376473730316)⟩,⟨(63092769204539,63244079364906),(63092769204539,63244079364906)⟩,⟨(0,2),(0,2)⟩,⟨(6036843963111,6048139026707),(6036843963111,6048139026707)⟩,⟨(220900613974500,221073030290250),(221792746244781,221966084399074)⟩⟩

theorem minor300Cell19Weight28 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(136897289/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight28First p hp y hy)
  have boundY : minorWeight p (34433/100000 : ℝ) y (0 : ℝ)≤minorWeight p (34433/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (34433/100000 : ℝ) y,minorWeight_swap p (34433/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(34433/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (34433/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight28Data.range (RatInterval.point (34433/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((136897289/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight29Corner0 : MinorBoxPowers := ⟨⟨(6246765737349,6250584093470),(6246765737349,6250584093470)⟩,⟨(6246765737349,6250584093470),(6246765737349,6250584093470)⟩,⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(7189410322397,7198202110029),(7189410322397,7198202110029)⟩,⟨(114283364271868,114353565413616),(114513330534675,114583731001579)⟩⟩
private theorem minor300Cell19Weight29Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (10334821/200000000 : ℝ)≤minorWeight p (85833/100000 : ℝ) (85833/100000 : ℝ) (143433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (85833/100000:ℚ))
    (RatInterval.point_contains (85833/100000:ℚ)) (RatInterval.point_contains (143433/100000:ℚ))
  have h0 : (((10334821/200000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight29Corner0.range
    (RatInterval.point (85833/100000:ℚ)) (RatInterval.point (85833/100000:ℚ))
    (RatInterval.point (143433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight29Corner1 : MinorBoxPowers := ⟨⟨(6246765737349,6250584093470),(6246765737349,6250584093470)⟩,⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(12507382470391,12517789498028),(12507382470391,12517789498028)⟩,⟨(241296868528613,241490580489586),(241849228756624,242043523658286)⟩⟩
private theorem minor300Cell19Weight29Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (10334821/200000000 : ℝ)≤minorWeight p (85833/100000 : ℝ) (143433/100000 : ℝ) (143433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (85833/100000:ℚ))
    (RatInterval.point_contains (143433/100000:ℚ)) (RatInterval.point_contains (143433/100000:ℚ))
  have h0 : (((10334821/200000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight29Corner1.range
    (RatInterval.point (85833/100000:ℚ)) (RatInterval.point (143433/100000:ℚ))
    (RatInterval.point (143433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight29Corner2 : MinorBoxPowers := ⟨⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(6246765737349,6250584093470),(6246765737349,6250584093470)⟩,⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(12507382470391,12517789498028),(12507382470391,12517789498028)⟩,⟨(241296868528613,241490580489586),(241849228756624,242043523658286)⟩⟩
private theorem minor300Cell19Weight29Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (10334821/200000000 : ℝ)≤minorWeight p (143433/100000 : ℝ) (85833/100000 : ℝ) (143433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (143433/100000:ℚ))
    (RatInterval.point_contains (85833/100000:ℚ)) (RatInterval.point_contains (143433/100000:ℚ))
  have h0 : (((10334821/200000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight29Corner2.range
    (RatInterval.point (143433/100000:ℚ)) (RatInterval.point (85833/100000:ℚ))
    (RatInterval.point (143433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight29Corner3 : MinorBoxPowers := ⟨⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(30328614887933,30372404333526),(30328614887933,30372404333526)⟩,⟨(21732456781499,21795258149161),(21732456781499,21795258149161)⟩,⟨(403819827788193,404196475631590),(404796852495504,405174658435496)⟩⟩
private theorem minor300Cell19Weight29Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (10334821/200000000 : ℝ)≤minorWeight p (143433/100000 : ℝ) (143433/100000 : ℝ) (143433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (143433/100000:ℚ))
    (RatInterval.point_contains (143433/100000:ℚ)) (RatInterval.point_contains (143433/100000:ℚ))
  have h0 : (((10334821/200000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight29Corner3.range
    (RatInterval.point (143433/100000:ℚ)) (RatInterval.point (143433/100000:ℚ))
    (RatInterval.point (143433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight29 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (10334821/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight29Corner0Sound p hp) (minor300Cell19Weight29Corner1Sound p hp) (minor300Cell19Weight29Corner2Sound p hp) (minor300Cell19Weight29Corner3Sound p hp)

private def minor300Cell19Weight30Corner0 : MinorBoxPowers := ⟨⟨(3777521140224,3782300110448),(3777521140224,3782300110448)⟩,⟨(7105832218069,7108985961952),(7105832218069,7108985961952)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(6305459686199,6316238829572),(6305459686199,6316238829572)⟩,⟨(44789395608386,44806327451688),(44830357369685,44847315032009)⟩⟩
private theorem minor300Cell19Weight30Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (59531859/500000000 : ℝ)≤minorWeight p (218701/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (218701/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((59531859/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight30Corner0.range
    (RatInterval.point (218701/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight30Corner1 : MinorBoxPowers := ⟨⟨(3777521140224,3782300110448),(3777521140224,3782300110448)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(7917337082166,7924187959607),(7917337082166,7924187959607)⟩,⟨(66408711511840,66440412186523),(66464897384536,66496639055876)⟩⟩
private theorem minor300Cell19Weight30Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (59531859/500000000 : ℝ)≤minorWeight p (218701/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (218701/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((59531859/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight30Corner1.range
    (RatInterval.point (218701/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight30Corner2 : MinorBoxPowers := ⟨⟨(9347684765905,9348503712368),(9347684765905,9348503712368)⟩,⟨(7105832218069,7108985961952),(7105832218069,7108985961952)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(8663557759429,8668162207657),(8663557759429,8668162207657)⟩,⟨(63140699047652,63170036154253),(63173797323361,63203158157819)⟩⟩
private theorem minor300Cell19Weight30Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (59531859/500000000 : ℝ)≤minorWeight p (293501/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (293501/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((59531859/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight30Corner2.range
    (RatInterval.point (293501/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight30Corner3 : MinorBoxPowers := ⟨⟨(9347684765905,9348503712368),(9347684765905,9348503712368)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(10874849487361,10878240528976),(10874849487361,10878240528976)⟩,⟨(87607293797219,87655234907570),(87654206447099,87702185064582)⟩⟩
private theorem minor300Cell19Weight30Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (59531859/500000000 : ℝ)≤minorWeight p (293501/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (293501/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((59531859/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight30Corner3.range
    (RatInterval.point (293501/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight30 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (59531859/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight30Corner0Sound p hp) (minor300Cell19Weight30Corner1Sound p hp) (minor300Cell19Weight30Corner2Sound p hp) (minor300Cell19Weight30Corner3Sound p hp)

private def minor300Cell19Weight31Corner0 : MinorBoxPowers := ⟨⟨(7105832218069,7108985961952),(7105832218069,7108985961952)⟩,⟨(7105832218069,7108985961952),(7105832218069,7108985961952)⟩,⟨(9347684765905,9348503712368),(9347684765905,9348503712368)⟩,⟨(7869329972291,7876316728487),(7869329972291,7876316728487)⟩,⟨(42008503729055,42023705281566),(42029789042752,42045003666588)⟩⟩
private theorem minor300Cell19Weight31Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (70676529/500000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (293501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (293501/300000:ℚ))
  have h0 : (((70676529/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (293501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight31Corner1 : MinorBoxPowers := ⟨⟨(7105832218069,7108985961952),(7105832218069,7108985961952)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(9347684765905,9348503712368),(9347684765905,9348503712368)⟩,⟨(9880982688350,9881420869287),(9880982688350,9881420869287)⟩,⟨(63140699047652,63170036154253),(63173797323361,63203158157819)⟩⟩
private theorem minor300Cell19Weight31Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (70676529/500000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (293501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (293501/300000:ℚ))
  have h0 : (((70676529/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (293501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight31Corner2 : MinorBoxPowers := ⟨⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(7105832218069,7108985961952),(7105832218069,7108985961952)⟩,⟨(9347684765905,9348503712368),(9347684765905,9348503712368)⟩,⟨(9880982688350,9881420869287),(9880982688350,9881420869287)⟩,⟨(63140699047652,63170036154253),(63173797323361,63203158157819)⟩⟩
private theorem minor300Cell19Weight31Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (70676529/500000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (293501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (293501/300000:ℚ))
  have h0 : (((70676529/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (293501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight31Corner3 : MinorBoxPowers := ⟨⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(13595098771791,13600529484948),(13595098771791,13600529484948)⟩,⟨(9347684765905,9348503712368),(9347684765905,9348503712368)⟩,⟨(12396972057104,12406878251550),(12396972057104,12406878251550)⟩,⟨(87607293797219,87655234907570),(87654206447099,87702185064582)⟩⟩
private theorem minor300Cell19Weight31Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (70676529/500000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (293501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (293501/300000:ℚ))
  have h0 : (((70676529/500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (293501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight31 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (70676529/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight31Corner0Sound p hp) (minor300Cell19Weight31Corner1Sound p hp) (minor300Cell19Weight31Corner2Sound p hp) (minor300Cell19Weight31Corner3Sound p hp)

private theorem minor300Cell19Weight32First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (112799/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (112799/300000 : ℝ)
  have h2 : (⟨(112799/300000:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (112799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (12336898073/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(59948169046289/10000000000000:ℚ), (7510992847703/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) (right:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59948169046289/10000000000000:ℚ), (1893169334517/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32252114946903/5000000000000:ℚ), (16356983050227/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(98309774423/2000000000000:ℚ), (12336898073/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) (right:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(100177660137/500000000000:ℚ), (1006690882757/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15622712032073/2500000000000:ℚ), (7928047374771/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15622712032073/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight32Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((112799/300000 : ℝ)^p+(179/100 : ℝ)^p) (112799/300000 : ℝ) := by
  let v0 : ℝ := (112799/300000 : ℝ)
  have h0 : (⟨(112799/300000:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (112799/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(98309774423/2000000000000:ℚ), (12336898073/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) (right:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(59948169046289/10000000000000:ℚ), (7510992847703/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) (right:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15109929479601/2500000000000:ℚ), (1893169334517/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32516568240101/5000000000000:ℚ), (16356983050227/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(100177660137/500000000000:ℚ), (1006690882757/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(984683667417/156250000000:ℚ), (7928047374771/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (984683667417/156250000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight32Data : MinorBoxPowers := ⟨⟨(491548872115,493475922920),(491548872115,493475922920)⟩,⟨(491548872115,493475922920),(491548872115,493475922920)⟩,⟨(59948169046289,60087942781624),(59948169046289,60087942781624)⟩,⟨(1208919627699,1218417019343),(1208919627699,1218417019343)⟩,⟨(206314999195250,206472475919017),(207130198817405,207288503825028)⟩⟩

theorem minor300Cell19Weight32 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(29528077/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight32First p hp y hy)
  have boundY : minorWeight p (112799/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (112799/300000 : ℝ) (112799/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (112799/300000 : ℝ) y,minorWeight_swap p (112799/300000 : ℝ) (112799/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(112799/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (112799/300000:ℚ)) (RatInterval.point_contains (112799/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor300Cell19Weight32Data.range (RatInterval.point (112799/300000:ℚ)) (RatInterval.point (112799/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((29528077/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight33First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (112799/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (112799/300000 : ℝ)
  have h2 : (⟨(112799/300000:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (112799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(59948169046289/10000000000000:ℚ), (115008040214201/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) (right:=powerIntervalFromScaled (221/100:ℚ) (114643816113092,115008040214201)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59948169046289/10000000000000:ℚ), (115008040214203/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32252114946903/5000000000000:ℚ), (6210434171567/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(98309774423/2000000000000:ℚ), (12336898073/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) (right:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(100177660137/500000000000:ℚ), (1006690882757/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15622712032073/2500000000000:ℚ), (611025651143/50000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15622712032073/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight33Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((112799/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (112799/300000 : ℝ)
  have h0 : (⟨(112799/300000:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (112799/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(98309774423/2000000000000:ℚ), (12336898073/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) (right:=powerIntervalFromScaled (112799/300000:ℚ) (491548872115,493475922920)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(98309774423/2000000000000:ℚ), (246737961461/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(105781317279/2000000000000:ℚ), (133238499189/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(59948169046289/10000000000000:ℚ), (7510992847703/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) (right:=powerIntervalFromScaled (179/100:ℚ) (59948169046289,60087942781624)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(244348737032673/10000000000000:ℚ), (122579403274513/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-244629899962631/10000000000000:ℚ), (-243815783035917/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-243815783035917/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight33Data : MinorBoxPowers := ⟨⟨(491548872115,493475922920),(491548872115,493475922920)⟩,⟨(59948169046289,60087942781624),(59948169046289,60087942781624)⟩,⟨(0,2),(0,2)⟩,⟨(6520486315896,6530821889575),(6520486315896,6530821889575)⟩,⟨(203534889790876,203689547915474),(204334763811061,204490231907561)⟩⟩

theorem minor300Cell19Weight33 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(40108737/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight33First p hp y hy)
  have boundY : minorWeight p (112799/300000 : ℝ) y (0 : ℝ)≤minorWeight p (112799/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (112799/300000 : ℝ) y,minorWeight_swap p (112799/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(112799/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (112799/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight33Data.range (RatInterval.point (112799/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((40108737/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight34Corner0 : MinorBoxPowers := ⟨⟨(5258693464551,5263084615565),(5258693464551,5263084615565)⟩,⟨(5258693464551,5263084615565),(5258693464551,5263084615565)⟩,⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(6371651339324,6382296783854),(6371651339324,6382296783854)⟩,⟨(119528636609627,119603412718907),(119808216278331,119883237892454)⟩⟩
private theorem minor300Cell19Weight34Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (110808759/2500000000 : ℝ)≤minorWeight p (243499/300000 : ℝ) (243499/300000 : ℝ) (444299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (243499/300000:ℚ))
    (RatInterval.point_contains (243499/300000:ℚ)) (RatInterval.point_contains (444299/300000:ℚ))
  have h0 : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight34Corner0.range
    (RatInterval.point (243499/300000:ℚ)) (RatInterval.point (243499/300000:ℚ))
    (RatInterval.point (444299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight34Corner1 : MinorBoxPowers := ⟨⟨(5258693464551,5263084615565),(5258693464551,5263084615565)⟩,⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(12190027600658,12199004990755),(12190027600658,12199004990755)⟩,⟨(274096956053865,274325813223092),(274794391863356,275024007534519)⟩⟩
private theorem minor300Cell19Weight34Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (110808759/2500000000 : ℝ)≤minorWeight p (243499/300000 : ℝ) (444299/300000 : ℝ) (444299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (243499/300000:ℚ))
    (RatInterval.point_contains (444299/300000:ℚ)) (RatInterval.point_contains (444299/300000:ℚ))
  have h0 : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight34Corner1.range
    (RatInterval.point (243499/300000:ℚ)) (RatInterval.point (444299/300000:ℚ))
    (RatInterval.point (444299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight34Corner2 : MinorBoxPowers := ⟨⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(5258693464551,5263084615565),(5258693464551,5263084615565)⟩,⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(12190027600658,12199004990755),(12190027600658,12199004990755)⟩,⟨(274096956053865,274325813223092),(274794391863356,275024007534519)⟩⟩
private theorem minor300Cell19Weight34Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (110808759/2500000000 : ℝ)≤minorWeight p (444299/300000 : ℝ) (243499/300000 : ℝ) (444299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (444299/300000:ℚ))
    (RatInterval.point_contains (243499/300000:ℚ)) (RatInterval.point_contains (444299/300000:ℚ))
  have h0 : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight34Corner2.range
    (RatInterval.point (444299/300000:ℚ)) (RatInterval.point (243499/300000:ℚ))
    (RatInterval.point (444299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight34Corner3 : MinorBoxPowers := ⟨⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(33467583320689,33520197560733),(33467583320689,33520197560733)⟩,⟨(23282648541321,23355911182074),(23282648541321,23355911182074)⟩,⟨(476240355673200,476704372533600),(477495012520318,477960568829909)⟩⟩
private theorem minor300Cell19Weight34Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (110808759/2500000000 : ℝ)≤minorWeight p (444299/300000 : ℝ) (444299/300000 : ℝ) (444299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (444299/300000:ℚ))
    (RatInterval.point_contains (444299/300000:ℚ)) (RatInterval.point_contains (444299/300000:ℚ))
  have h0 : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight34Corner3.range
    (RatInterval.point (444299/300000:ℚ)) (RatInterval.point (444299/300000:ℚ))
    (RatInterval.point (444299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight34 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (110808759/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight34Corner0Sound p hp) (minor300Cell19Weight34Corner1Sound p hp) (minor300Cell19Weight34Corner2Sound p hp) (minor300Cell19Weight34Corner3Sound p hp)

private def minor300Cell19Weight35Corner0 : MinorBoxPowers := ⟨⟨(3517796585949,3522572837070),(3517796585949,3522572837070)⟩,⟨(6745383255607,6748833277926),(6745383255607,6748833277926)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(6038671565366,6049963265859),(6038671565366,6049963265859)⟩,⟨(44653214092687,44670060166014),(44698070015531,44714944328505)⟩⟩
private theorem minor300Cell19Weight35Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (280870727/2500000000 : ℝ)≤minorWeight p (213701/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (213701/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((280870727/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight35Corner0.range
    (RatInterval.point (213701/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight35Corner1 : MinorBoxPowers := ⟨⟨(3517796585949,3522572837070),(3517796585949,3522572837070)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(7835299254152,7842381675745),(7835299254152,7842381675745)⟩,⟨(69642477117158,69676556547297),(69707024910219,69741152213241)⟩⟩
private theorem minor300Cell19Weight35Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (280870727/2500000000 : ℝ)≤minorWeight p (213701/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (213701/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((280870727/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight35Corner1.range
    (RatInterval.point (213701/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight35Corner2 : MinorBoxPowers := ⟨⟨(9846900960873,9847098262912),(9846900960873,9847098262912)⟩,⟨(6745383255607,6748833277926),(6745383255607,6748833277926)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(8663468176505,8668072909086),(8663468176505,8668072909086)⟩,⟨(65675388427405,65706555128001),(65711409155002,65742602036280)⟩⟩
private theorem minor300Cell19Weight35Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (280870727/2500000000 : ℝ)≤minorWeight p (298501/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (298501/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((280870727/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight35Corner2.range
    (RatInterval.point (298501/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight35Corner3 : MinorBoxPowers := ⟨⟨(9846900960873,9847098262912),(9846900960873,9847098262912)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(11236156842443,11241026276554),(11236156842443,11241026276554)⟩,⟨(94336704876445,94390089358383),(94390696661707,94444125318912)⟩⟩
private theorem minor300Cell19Weight35Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (280870727/2500000000 : ℝ)≤minorWeight p (298501/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (298501/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((280870727/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight35Corner3.range
    (RatInterval.point (298501/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight35 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (280870727/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight35Corner0Sound p hp) (minor300Cell19Weight35Corner1Sound p hp) (minor300Cell19Weight35Corner2Sound p hp) (minor300Cell19Weight35Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell19CertifiedGain3 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 3 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 3 r j:ℝ)≤g := by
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
    have hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(233701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((173520257/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((173520257/1000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(233701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((173520257/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((173520257/1000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1006163893/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(162458101/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1006163893/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(162458101/1000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(233701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((173520257/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((173520257/1000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1006163893/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(162458101/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1006163893/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(162458101/1000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(233701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((173520257/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((173520257/1000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28060157/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(12472187/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((54488381/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(193752101/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((54488381/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(193752101/10000000000 : ℝ) :=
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
    have hz : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1006163893/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(162458101/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1006163893/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(162458101/1000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(233701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((173520257/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((173520257/1000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(233701/300000:ℚ), (278501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(233701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((173520257/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((173520257/1000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1400853859/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((54488381/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(193752101/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28060157/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(12472187/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((54488381/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(193752101/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((54488381/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(193752101/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3499/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3499/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((54488381/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(193752101/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3499/300000:ℚ), (84299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28060157/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(12472187/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(285499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((656696153/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(656696153/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(285499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((656696153/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(656696153/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(285499/300000:ℚ), (402299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(285499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((656696153/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((656696153/10000000000:ℚ):ℚ):ℝ)≤(656696153/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain4 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 4 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 4 r j:ℝ)≤g := by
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
    have hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(228701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102938201/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102938201/625000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(228701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102938201/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102938201/625000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1919790401/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(309974851/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1919790401/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(309974851/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(228701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102938201/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102938201/625000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1919790401/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(309974851/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1919790401/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(309974851/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(228701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102938201/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102938201/625000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((38192047/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(16975613/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((130242061/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3618127/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((130242061/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3618127/156250000 : ℝ) :=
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
    have hz : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1919790401/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(309974851/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1919790401/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(309974851/2000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(228701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102938201/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102938201/625000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(228701/300000:ℚ), (283501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(228701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((102938201/625000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((102938201/625000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1329655717/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((130242061/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3618127/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((38192047/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(16975613/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((130242061/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3618127/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((130242061/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3618127/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((130242061/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(3618127/156250000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (93799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((38192047/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(16975613/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(271499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((592483659/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(592483659/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(271499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((592483659/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(592483659/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(271499/300000:ℚ), (416299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(271499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((592483659/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((592483659/10000000000:ℚ):ℚ):ℝ)≤(592483659/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain5 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/2:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 5 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 5 r j:ℝ)≤g := by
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
    have hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(74567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((24376019/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((24376019/156250000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(74567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((24376019/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((24376019/156250000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((14662271/80000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(739816321/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((14662271/80000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(739816321/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(74567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((24376019/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((24376019/156250000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((14662271/80000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(739816321/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((14662271/80000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(739816321/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(74567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((24376019/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((24376019/156250000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((6355017/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(45194879/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((307994043/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(136897289/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((307994043/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(136897289/5000000000 : ℝ) :=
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
    have hz : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((14662271/80000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(739816321/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((14662271/80000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(739816321/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(74567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((24376019/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((24376019/156250000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(74567/100000:ℚ), (96167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(74567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((24376019/156250000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((24376019/156250000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1259462967/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((307994043/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(136897289/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((6355017/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(45194879/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((307994043/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(136897289/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((307994043/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(136897289/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((307994043/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(136897289/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (34433/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((6355017/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(45194879/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(85833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((10334821/200000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((10334821/200000000:ℚ):ℚ):ℝ)≤(10334821/200000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(85833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((10334821/200000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((10334821/200000000:ℚ):ℚ):ℝ)≤(10334821/200000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(85833/100000:ℚ), (143433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(85833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((10334821/200000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((10334821/200000000:ℚ):ℚ):ℝ)≤(10334821/200000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell19Weight36Corner0 : MinorBoxPowers := ⟨⟨(6745383255607,6748833277926),(6745383255607,6748833277926)⟩,⟨(6745383255607,6748833277926),(6745383255607,6748833277926)⟩,⟨(9846900960873,9847098262912),(9846900960873,9847098262912)⟩,⟨(7587218161074,7594981327391),(7587218161074,7594981327391)⟩,⟨(41348554163820,41363351797453),(41369617782719,41384428267414)⟩⟩
private theorem minor300Cell19Weight36Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (675635157/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (298501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (298501/300000:ℚ))
  have h0 : (((675635157/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (298501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight36Corner1 : MinorBoxPowers := ⟨⟨(6745383255607,6748833277926),(6745383255607,6748833277926)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(9846900960873,9847098262912),(9846900960873,9847098262912)⟩,⟨(9844569977859,9845141164025),(9844569977859,9845141164025)⟩,⟨(65675388427405,65706555128001),(65711409155002,65742602036280)⟩⟩
private theorem minor300Cell19Weight36Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (675635157/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (298501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (298501/300000:ℚ))
  have h0 : (((675635157/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (298501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight36Corner2 : MinorBoxPowers := ⟨⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(6745383255607,6748833277926),(6745383255607,6748833277926)⟩,⟨(9846900960873,9847098262912),(9846900960873,9847098262912)⟩,⟨(9844569977859,9845141164025),(9844569977859,9845141164025)⟩,⟨(65675388427405,65706555128001),(65711409155002,65742602036280)⟩⟩
private theorem minor300Cell19Weight36Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (675635157/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (298501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (298501/300000:ℚ))
  have h0 : (((675635157/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (298501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight36Corner3 : MinorBoxPowers := ⟨⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(14170808780020,14177234072768),(14170808780020,14177234072768)⟩,⟨(9846900960873,9847098262912),(9846900960873,9847098262912)⟩,⟨(12761954290789,12773529901408),(12761954290789,12773529901408)⟩,⟨(94336704876445,94390089358383),(94390696661707,94444125318912)⟩⟩
private theorem minor300Cell19Weight36Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (675635157/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (298501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (298501/300000:ℚ))
  have h0 : (((675635157/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (298501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight36 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (675635157/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight36Corner0Sound p hp) (minor300Cell19Weight36Corner1Sound p hp) (minor300Cell19Weight36Corner2Sound p hp) (minor300Cell19Weight36Corner3Sound p hp)

private theorem minor300Cell19Weight37First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (122299/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (122299/300000 : ℝ)
  have h2 : (⟨(122299/300000:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (122299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (632831194921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7113887275479/1250000000000:ℚ), (11407986866687/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) (right:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7113887275479/1250000000000:ℚ), (14418191382089/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61236341667323/10000000000000:ℚ), (99658538833/16000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(25222554967/400000000000:ℚ), (632831194921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) (right:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2570178351137/10000000000000:ℚ), (1290975637639/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11730878078409/2000000000000:ℚ), (1866137763109/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11730878078409/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight37Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((122299/300000 : ℝ)^p+(44/25 : ℝ)^p) (122299/300000 : ℝ) := by
  let v0 : ℝ := (122299/300000 : ℝ)
  have h0 : (⟨(122299/300000:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (122299/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(25222554967/400000000000:ℚ), (632831194921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) (right:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(7113887275479/1250000000000:ℚ), (11407986866687/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) (right:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57541662078007/10000000000000:ℚ), (14418191382089/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12382965679187/2000000000000:ℚ), (99658538833/16000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2570178351137/10000000000000:ℚ), (1290975637639/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(59332877120657/10000000000000:ℚ), (1866137763109/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (59332877120657/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight37Data : MinorBoxPowers := ⟨⟨(630563874175,632831194921),(630563874175,632831194921)⟩,⟨(630563874175,632831194921),(630563874175,632831194921)⟩,⟨(56911098203832,57039934333435),(56911098203832,57039934333435)⟩,⟨(1439632249085,1450003843710),(1439632249085,1450003843710)⟩,⟨(190908025439029,191050004486414),(191641684822089,191784394926375)⟩⟩

theorem minor300Cell19Weight37 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(75953007/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight37First p hp y hy)
  have boundY : minorWeight p (122299/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (122299/300000 : ℝ) (122299/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (122299/300000 : ℝ) y,minorWeight_swap p (122299/300000 : ℝ) (122299/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(122299/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (122299/300000:ℚ)) (RatInterval.point_contains (122299/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor300Cell19Weight37Data.range (RatInterval.point (122299/300000:ℚ)) (RatInterval.point (122299/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((75953007/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight38First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (122299/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (122299/300000 : ℝ)
  have h2 : (⟨(122299/300000:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (122299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7113887275479/1250000000000:ℚ), (119884737441411/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) (right:=powerIntervalFromScaled (56/25:ℚ) (119498623968912,119884737441411)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7113887275479/1250000000000:ℚ), (119884737441413/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61236341667323/10000000000000:ℚ), (129475516436727/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(25222554967/400000000000:ℚ), (632831194921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) (right:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2570178351137/10000000000000:ℚ), (1290975637639/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11730878078409/2000000000000:ℚ), (12690533808559/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11730878078409/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight38Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((122299/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (122299/300000 : ℝ)
  have h0 : (⟨(122299/300000:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (122299/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25222554967/400000000000:ℚ), (632831194921/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) (right:=powerIntervalFromScaled (122299/300000:ℚ) (630563874175,632831194921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(25222554967/400000000000:ℚ), (632831194923/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(169621682153/2500000000000:ℚ), (683457690517/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(7113887275479/1250000000000:ℚ), (11407986866687/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) (right:=powerIntervalFromScaled (44/25:ℚ) (56911098203832,57039934333435)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(231969636278819/10000000000000:ℚ), (46544586416083/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-232044445351803/10000000000000:ℚ), (-115643089294151/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-115643089294151/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight38Data : MinorBoxPowers := ⟨⟨(630563874175,632831194921),(630563874175,632831194921)⟩,⟨(56911098203832,57039934333435),(56911098203832,57039934333435)⟩,⟨(0,2),(0,2)⟩,⟨(6986818549249,6996103202325),(6986818549249,6996103202325)⟩,⟨(187454729947413,187593277550137),(188170628267441,188309885929356)⟩⟩

theorem minor300Cell19Weight38 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(186607807/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight38First p hp y hy)
  have boundY : minorWeight p (122299/300000 : ℝ) y (0 : ℝ)≤minorWeight p (122299/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (122299/300000 : ℝ) y,minorWeight_swap p (122299/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(122299/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (122299/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight38Data.range (RatInterval.point (122299/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((186607807/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight39Corner0 : MinorBoxPowers := ⟨⟨(4381990097711,4386688070965),(4381990097711,4386688070965)⟩,⟨(4381990097711,4386688070965),(4381990097711,4386688070965)⟩,⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(5606665062015,5618693424276),(5606665062015,5618693424276)⟩,⟨(126889691827747,126970985713229),(127224891743343,127306485041915)⟩⟩
private theorem minor300Cell19Weight39Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (15099193/400000000 : ℝ)≤minorWeight p (229499/300000 : ℝ) (229499/300000 : ℝ) (458299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (229499/300000:ℚ))
    (RatInterval.point_contains (229499/300000:ℚ)) (RatInterval.point_contains (458299/300000:ℚ))
  have h0 : (((15099193/400000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight39Corner0.range
    (RatInterval.point (229499/300000:ℚ)) (RatInterval.point (229499/300000:ℚ))
    (RatInterval.point (458299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight39Corner1 : MinorBoxPowers := ⟨⟨(4381990097711,4386688070965),(4381990097711,4386688070965)⟩,⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(11825824367169,11833199146345),(11825824367169,11833199146345)⟩,⟨(312142734816725,312413594250945),(313011780074701,313283613177723)⟩⟩
private theorem minor300Cell19Weight39Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (15099193/400000000 : ℝ)≤minorWeight p (229499/300000 : ℝ) (458299/300000 : ℝ) (458299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (229499/300000:ℚ))
    (RatInterval.point_contains (458299/300000:ℚ)) (RatInterval.point_contains (458299/300000:ℚ))
  have h0 : (((15099193/400000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight39Corner1.range
    (RatInterval.point (229499/300000:ℚ)) (RatInterval.point (458299/300000:ℚ))
    (RatInterval.point (458299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight39Corner2 : MinorBoxPowers := ⟨⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(4381990097711,4386688070965),(4381990097711,4386688070965)⟩,⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(11825824367169,11833199146345),(11825824367169,11833199146345)⟩,⟨(312142734816725,312413594250945),(313011780074701,313283613177723)⟩⟩
private theorem minor300Cell19Weight39Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (15099193/400000000 : ℝ)≤minorWeight p (458299/300000 : ℝ) (229499/300000 : ℝ) (458299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (458299/300000:ℚ))
    (RatInterval.point_contains (229499/300000:ℚ)) (RatInterval.point_contains (458299/300000:ℚ))
  have h0 : (((15099193/400000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight39Corner2.range
    (RatInterval.point (458299/300000:ℚ)) (RatInterval.point (229499/300000:ℚ))
    (RatInterval.point (458299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight39Corner3 : MinorBoxPowers := ⟨⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(36818752238428,36881211370599),(36818752238428,36881211370599)⟩,⟨(24890149969557,24974668628890),(24890149969557,24974668628890)⟩,⟨(558781535087590,559348510814264),(560370107236494,560939096249158)⟩⟩
private theorem minor300Cell19Weight39Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (15099193/400000000 : ℝ)≤minorWeight p (458299/300000 : ℝ) (458299/300000 : ℝ) (458299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (458299/300000:ℚ))
    (RatInterval.point_contains (458299/300000:ℚ)) (RatInterval.point_contains (458299/300000:ℚ))
  have h0 : (((15099193/400000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight39Corner3.range
    (RatInterval.point (458299/300000:ℚ)) (RatInterval.point (458299/300000:ℚ))
    (RatInterval.point (458299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight39 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (15099193/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight39Corner0Sound p hp) (minor300Cell19Weight39Corner1Sound p hp) (minor300Cell19Weight39Corner2Sound p hp) (minor300Cell19Weight39Corner3Sound p hp)

private def minor300Cell19Weight40Corner0 : MinorBoxPowers := ⟨⟨(3270409140231,3275159649690),(3270409140231,3275159649690)⟩,⟨(6397489930517,6401202210834),(6397489930517,6401202210834)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(5777938745414,5789689268420),(5777938745414,5789689268420)⟩,⟨(44642993063502,44659832703633),(44691797467079,44708667830403)⟩⟩
private theorem minor300Cell19Weight40Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1058250531/10000000000 : ℝ)≤minorWeight p (69567/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (69567/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1058250531/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight40Corner0.range
    (RatInterval.point (69567/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight40Corner1 : MinorBoxPowers := ⟨⟨(3270409140231,3275159649690),(3270409140231,3275159649690)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(7748025970705,7755351229631),(7748025970705,7755351229631)⟩,⟨(73105096481370,73141764976680),(73178698421407,73215422406436)⟩⟩
private theorem minor300Cell19Weight40Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1058250531/10000000000 : ℝ)≤minorWeight p (69567/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (69567/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1058250531/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight40Corner1.range
    (RatInterval.point (69567/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight40Corner2 : MinorBoxPowers := ⟨⟨(10363335763736,10363816734442),(10363335763736,10363816734442)⟩,⟨(6397489930517,6401202210834),(6397489930517,6401202210834)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(8658035803927,8662657773442),(8658035803927,8662657773442)⟩,⟨(68417277735561,68450451355367),(68459715644773,68492920547664)⟩⟩
private theorem minor300Cell19Weight40Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1058250531/10000000000 : ℝ)≤minorWeight p (101167/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (101167/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1058250531/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight40Corner2.range
    (RatInterval.point (101167/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight40Corner3 : MinorBoxPowers := ⟨⟨(10363335763736,10363816734442),(10363335763736,10363816734442)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(11603723533415,11610141474305),(11603723533415,11610141474305)⟩,⟨(101476956788791,101536249316596),(101542755722253,101602103297556)⟩⟩
private theorem minor300Cell19Weight40Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1058250531/10000000000 : ℝ)≤minorWeight p (101167/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (101167/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1058250531/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight40Corner3.range
    (RatInterval.point (101167/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight40 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1058250531/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight40Corner0Sound p hp) (minor300Cell19Weight40Corner1Sound p hp) (minor300Cell19Weight40Corner2Sound p hp) (minor300Cell19Weight40Corner3Sound p hp)

private def minor300Cell19Weight41Corner0 : MinorBoxPowers := ⟨⟨(6397489930517,6401202210834),(6397489930517,6401202210834)⟩,⟨(6397489930517,6401202210834),(6397489930517,6401202210834)⟩,⟨(10363335763736,10363816734442),(10363335763736,10363816734442)⟩,⟨(7310629795351,7319116555440),(7310629795351,7319116555440)⟩,⟨(40817706904821,40832181562106),(40841047517192,40855536338861)⟩⟩
private theorem minor300Cell19Weight41Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (258510621/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (101167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (101167/100000:ℚ))
  have h0 : (((258510621/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (101167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight41Corner1 : MinorBoxPowers := ⟨⟨(6397489930517,6401202210834),(6397489930517,6401202210834)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(10363335763736,10363816734442),(10363335763736,10363816734442)⟩,⟨(9803314298120,9804035578845),(9803314298120,9804035578845)⟩,⟨(68417277735561,68450451355367),(68459715644773,68492920547664)⟩⟩
private theorem minor300Cell19Weight41Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (258510621/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (101167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (101167/100000:ℚ))
  have h0 : (((258510621/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (101167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight41Corner2 : MinorBoxPowers := ⟨⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(6397489930517,6401202210834),(6397489930517,6401202210834)⟩,⟨(10363335763736,10363816734442),(10363335763736,10363816734442)⟩,⟨(9803314298120,9804035578845),(9803314298120,9804035578845)⟩,⟨(68417277735561,68450451355367),(68459715644773,68492920547664)⟩⟩
private theorem minor300Cell19Weight41Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (258510621/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (101167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (101167/100000:ℚ))
  have h0 : (((258510621/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (101167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight41Corner3 : MinorBoxPowers := ⟨⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(14762750163628,14770229842568),(14762750163628,14770229842568)⟩,⟨(10363335763736,10363816734442),(10363335763736,10363816734442)⟩,⟨(13132611416032,13145922296443),(13132611416032,13145922296443)⟩,⟨(101476956788791,101536249316596),(101542755722253,101602103297556)⟩⟩
private theorem minor300Cell19Weight41Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (258510621/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (101167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (101167/100000:ℚ))
  have h0 : (((258510621/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (101167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight41 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (258510621/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight41Corner0Sound p hp) (minor300Cell19Weight41Corner1Sound p hp) (minor300Cell19Weight41Corner2Sound p hp) (minor300Cell19Weight41Corner3Sound p hp)

private theorem minor300Cell19Weight42First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (43933/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (43933/100000 : ℝ)
  have h2 : (⟨(43933/100000:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43933/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (796571358117/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1686863087297/312500000000:ℚ), (1690565567717/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) (right:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1686863087297/312500000000:ℚ), (54894669525061/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5808206982181/1000000000000:ℚ), (29643121543533/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(396977465303/5000000000000:ℚ), (796571358117/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) (right:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(64723205943/200000000000:ℚ), (1625005570559/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13708014670173/2500000000000:ℚ), (14012520697479/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13708014670173/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight42Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((43933/100000 : ℝ)^p+(173/100 : ℝ)^p) (43933/100000 : ℝ) := by
  let v0 : ℝ := (43933/100000 : ℝ)
  have h0 : (⟨(43933/100000:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43933/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(396977465303/5000000000000:ℚ), (796571358117/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) (right:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1686863087297/312500000000:ℚ), (1690565567717/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) (right:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5477357372411/1000000000000:ℚ), (54894669525061/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29468182663571/5000000000000:ℚ), (29643121543533/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(64723205943/200000000000:ℚ), (1625005570559/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(6960794273253/1250000000000:ℚ), (14012520697479/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (6960794273253/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight42Data : MinorBoxPowers := ⟨⟨(793954930606,796571358117),(793954930606,796571358117)⟩,⟨(793954930606,796571358117),(793954930606,796571358117)⟩,⟨(53979618793504,54098098166944),(53979618793504,54098098166944)⟩,⟨(1692108700431,1703279547766),(1692108700431,1703279547766)⟩,⟨(176808309062207,176936379975598),(177468105274511,177596820860841)⟩⟩

theorem minor300Cell19Weight42 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(48167407/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight42First p hp y hy)
  have boundY : minorWeight p (43933/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (43933/100000 : ℝ) (43933/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (43933/100000 : ℝ) y,minorWeight_swap p (43933/100000 : ℝ) (43933/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(43933/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (43933/100000:ℚ)) (RatInterval.point_contains (43933/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor300Cell19Weight42Data.range (RatInterval.point (43933/100000:ℚ)) (RatInterval.point (43933/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((48167407/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight43First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (43933/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (43933/100000 : ℝ)
  have h2 : (⟨(43933/100000:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43933/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1686863087297/312500000000:ℚ), (124899195254647/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) (right:=powerIntervalFromScaled (227/100:ℚ) (124490306653329,124899195254647)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1686863087297/312500000000:ℚ), (124899195254649/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5808206982181/1000000000000:ℚ), (134891130875021/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(396977465303/5000000000000:ℚ), (796571358117/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) (right:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(64723205943/200000000000:ℚ), (1625005570559/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13708014670173/2500000000000:ℚ), (131654970577871/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13708014670173/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight43Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((43933/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (43933/100000 : ℝ)
  have h0 : (⟨(43933/100000:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43933/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(396977465303/5000000000000:ℚ), (796571358117/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) (right:=powerIntervalFromScaled (43933/100000:ℚ) (793954930606,796571358117)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(396977465303/5000000000000:ℚ), (796571358119/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(213573876333/2500000000000:ℚ), (860297066769/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1686863087297/312500000000:ℚ), (1690565567717/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) (right:=powerIntervalFromScaled (173/100:ℚ) (53979618793504,54098098166944)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(110010463101161/5000000000000:ℚ), (55180060130283/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-1099329725079/50000000000:ℚ), (-219160629135553/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-219160629135553/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight43Data : MinorBoxPowers := ⟨⟨(793954930606,796571358117),(793954930606,796571358117)⟩,⟨(53979618793504,54098098166944),(53979618793504,54098098166944)⟩,⟨(0,2),(0,2)⟩,⟨(7435392869925,7443557932358),(7435392869925,7443557932358)⟩,⟨(172597508659154,172721480021882),(173237104837694,173361697244260)⟩⟩

theorem minor300Cell19Weight43 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(53908353/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight43First p hp y hy)
  have boundY : minorWeight p (43933/100000 : ℝ) y (0 : ℝ)≤minorWeight p (43933/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (43933/100000 : ℝ) y,minorWeight_swap p (43933/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(43933/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (43933/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight43Data.range (RatInterval.point (43933/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((53908353/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight44Corner0 : MinorBoxPowers := ⟨⟨(3609756722089,3614536692550),(3609756722089,3614536692550)⟩,⟨(3609756722089,3614536692550),(3609756722089,3614536692550)⟩,⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(4893953625191,4906923165140),(4893953625191,4906923165140)⟩,⟨(136477358467228,136567302392830),(136875844805585,136966152011418)⟩⟩
private theorem minor300Cell19Weight44Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (159705469/5000000000 : ℝ)≤minorWeight p (71833/100000 : ℝ) (71833/100000 : ℝ) (157433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (71833/100000:ℚ))
    (RatInterval.point_contains (71833/100000:ℚ)) (RatInterval.point_contains (157433/100000:ℚ))
  have h0 : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight44Corner0.range
    (RatInterval.point (71833/100000:ℚ)) (RatInterval.point (71833/100000:ℚ))
    (RatInterval.point (157433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight44Corner1 : MinorBoxPowers := ⟨⟨(3609756722089,3614536692550),(3609756722089,3614536692550)⟩,⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(11415098905711,11420716679714),(11415098905711,11420716679714)⟩,⟨(355986333123275,356307042091973),(357057766836689,357379711796415)⟩⟩
private theorem minor300Cell19Weight44Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (159705469/5000000000 : ℝ)≤minorWeight p (71833/100000 : ℝ) (157433/100000 : ℝ) (157433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (71833/100000:ℚ))
    (RatInterval.point_contains (157433/100000:ℚ)) (RatInterval.point_contains (157433/100000:ℚ))
  have h0 : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight44Corner1.range
    (RatInterval.point (71833/100000:ℚ)) (RatInterval.point (157433/100000:ℚ))
    (RatInterval.point (157433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight44Corner2 : MinorBoxPowers := ⟨⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(3609756722089,3614536692550),(3609756722089,3614536692550)⟩,⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(11415098905711,11420716679714),(11415098905711,11420716679714)⟩,⟨(355986333123275,356307042091973),(357057766836689,357379711796415)⟩⟩
private theorem minor300Cell19Weight44Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (159705469/5000000000 : ℝ)≤minorWeight p (157433/100000 : ℝ) (71833/100000 : ℝ) (157433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (157433/100000:ℚ))
    (RatInterval.point_contains (71833/100000:ℚ)) (RatInterval.point_contains (157433/100000:ℚ))
  have h0 : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight44Corner2.range
    (RatInterval.point (157433/100000:ℚ)) (RatInterval.point (71833/100000:ℚ))
    (RatInterval.point (157433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight44Corner3 : MinorBoxPowers := ⟨⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(40389324762007,40462710865740),(40389324762007,40462710865740)⟩,⟨(26555231994042,26651819667199),(26555231994042,26651819667199)⟩,⟨(652482671469326,653170246821651),(654469552629726,655159723862112)⟩⟩
private theorem minor300Cell19Weight44Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (159705469/5000000000 : ℝ)≤minorWeight p (157433/100000 : ℝ) (157433/100000 : ℝ) (157433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (157433/100000:ℚ))
    (RatInterval.point_contains (157433/100000:ℚ)) (RatInterval.point_contains (157433/100000:ℚ))
  have h0 : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight44Corner3.range
    (RatInterval.point (157433/100000:ℚ)) (RatInterval.point (157433/100000:ℚ))
    (RatInterval.point (157433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight44 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (159705469/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight44Corner0Sound p hp) (minor300Cell19Weight44Corner1Sound p hp) (minor300Cell19Weight44Corner2Sound p hp) (minor300Cell19Weight44Corner3Sound p hp)

private def minor300Cell19Weight45Corner0 : MinorBoxPowers := ⟨⟨(3035047353458,3039750816546),(3035047353458,3039750816546)⟩,⟨(6061921264255,6065863253233),(6061921264255,6065863253233)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(5523242335675,5535399054826),(5523242335675,5535399054826)⟩,⟨(44757752811299,44774664715977),(44810588143797,44827533344002)⟩⟩
private theorem minor300Cell19Weight45Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (99513991/1000000000 : ℝ)≤minorWeight p (203701/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (203701/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((99513991/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight45Corner0.range
    (RatInterval.point (203701/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight45Corner1 : MinorBoxPowers := ⟨⟨(3035047353458,3039750816546),(3035047353458,3039750816546)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(7655531122429,7663109783491),(7655531122429,7663109783491)⟩,⟨(76806243040510,76845724667587),(76889648428560,76929193976318)⟩⟩
private theorem minor300Cell19Weight45Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (99513991/1000000000 : ℝ)≤minorWeight p (203701/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (203701/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((99513991/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight45Corner1.range
    (RatInterval.point (203701/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight45Corner2 : MinorBoxPowers := ⟨⟨(10897534400868,10898752491166),(10897534400868,10898752491166)⟩,⟨(6061921264255,6065863253233),(6061921264255,6065863253233)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(8647261386738,8651917506274),(8647261386738,8651917506274)⟩,⟨(71376235189373,71411605685248),(71427106630323,71462515169996)⟩⟩
private theorem minor300Cell19Weight45Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (99513991/1000000000 : ℝ)≤minorWeight p (308501/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (308501/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((99513991/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight45Corner2.range
    (RatInterval.point (308501/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight45Corner3 : MinorBoxPowers := ⟨⟨(10897534400868,10898752491166),(10897534400868,10898752491166)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(11977563502033,11985600965284),(11977563502033,11985600965284)⟩,⟨(109047920167617,109113615501291),(109128680897897,109194445263178)⟩⟩
private theorem minor300Cell19Weight45Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (99513991/1000000000 : ℝ)≤minorWeight p (308501/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (308501/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((99513991/1000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight45Corner3.range
    (RatInterval.point (308501/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight45 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (99513991/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight45Corner0Sound p hp) (minor300Cell19Weight45Corner1Sound p hp) (minor300Cell19Weight45Corner2Sound p hp) (minor300Cell19Weight45Corner3Sound p hp)

private def minor300Cell19Weight46Corner0 : MinorBoxPowers := ⟨⟨(6061921264255,6065863253233),(6061921264255,6065863253233)⟩,⟨(6061921264255,6065863253233),(6061921264255,6065863253233)⟩,⟨(10897534400868,10898752491166),(10897534400868,10898752491166)⟩,⟨(7039549701567,7048708134608),(7039549701567,7048708134608)⟩,⟨(40414257268336,40428487623573),(40441023723217,40455270255073)⟩⟩
private theorem minor300Cell19Weight46Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (618573357/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (308501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (308501/300000:ℚ))
  have h0 : (((618573357/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (308501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight46Corner1 : MinorBoxPowers := ⟨⟨(6061921264255,6065863253233),(6061921264255,6065863253233)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(10897534400868,10898752491166),(10897534400868,10898752491166)⟩,⟨(9757220225543,9758108445712),(9757220225543,9758108445712)⟩,⟨(71376235189373,71411605685248),(71427106630323,71462515169996)⟩⟩
private theorem minor300Cell19Weight46Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (618573357/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (308501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (308501/300000:ℚ))
  have h0 : (((618573357/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (308501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight46Corner2 : MinorBoxPowers := ⟨⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(6061921264255,6065863253233),(6061921264255,6065863253233)⟩,⟨(10897534400868,10898752491166),(10897534400868,10898752491166)⟩,⟨(9757220225543,9758108445712),(9757220225543,9758108445712)⟩,⟨(71376235189373,71411605685248),(71427106630323,71462515169996)⟩⟩
private theorem minor300Cell19Weight46Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (618573357/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (308501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (308501/300000:ℚ))
  have h0 : (((618573357/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (308501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight46Corner3 : MinorBoxPowers := ⟨⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(15371156946353,15379752559817),(15371156946353,15379752559817)⟩,⟨(10897534400868,10898752491166),(10897534400868,10898752491166)⟩,⟨(13508954920512,13524067669922),(13508954920512,13524067669922)⟩,⟨(109047920167617,109113615501291),(109128680897897,109194445263178)⟩⟩
private theorem minor300Cell19Weight46Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (618573357/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (308501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (308501/300000:ℚ))
  have h0 : (((618573357/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (308501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight46 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (618573357/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight46Corner0Sound p hp) (minor300Cell19Weight46Corner1Sound p hp) (minor300Cell19Weight46Corner2Sound p hp) (minor300Cell19Weight46Corner3Sound p hp)

private theorem minor300Cell19Weight47First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (141299/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (141299/300000 : ℝ)
  have h2 : (⟨(141299/300000:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (141299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (986740277717/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10230359088137/2000000000000:ℚ), (10252096218851/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) (right:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10230359088137/2000000000000:ℚ), (13061805342993/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55039331894177/10000000000000:ℚ), (5642699908173/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(983773064169/10000000000000:ℚ), (986740277717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) (right:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(250616188097/625000000000:ℚ), (2012950166543/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(51013431561091/10000000000000:ℚ), (26208570036089/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (51013431561091/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight47Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((141299/300000 : ℝ)^p+(17/10 : ℝ)^p) (141299/300000 : ℝ) := by
  let v0 : ℝ := (141299/300000 : ℝ)
  have h0 : (⟨(141299/300000:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (141299/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(983773064169/10000000000000:ℚ), (986740277717/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) (right:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10230359088137/2000000000000:ℚ), (10252096218851/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) (right:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26067784252427/5000000000000:ℚ), (13061805342993/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28048935855611/5000000000000:ℚ), (5642699908173/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(250616188097/625000000000:ℚ), (2012950166543/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(6508996422267/1250000000000:ℚ), (26208570036089/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (6508996422267/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight47Data : MinorBoxPowers := ⟨⟨(983773064169,986740277717),(983773064169,986740277717)⟩,⟨(983773064169,986740277717),(983773064169,986740277717)⟩,⟨(51151795440685,51260481094255),(51151795440685,51260481094255)⟩,⟨(1966611255720,1978492361114),(1966611255720,1978492361114)⟩,⟨(163956074213832,164071714351251),(164549055656128,164665263883016)⟩⟩

theorem minor300Cell19Weight47 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(120672099/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight47First p hp y hy)
  have boundY : minorWeight p (141299/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (141299/300000 : ℝ) (141299/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (141299/300000 : ℝ) y,minorWeight_swap p (141299/300000 : ℝ) (141299/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(141299/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (141299/300000:ℚ)) (RatInterval.point_contains (141299/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor300Cell19Weight47Data.range (RatInterval.point (141299/300000:ℚ)) (RatInterval.point (141299/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((120672099/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell19CertifiedGain6 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((7/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 6 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 6 r j:ℝ)≤g := by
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
    have hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(218701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737406219/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737406219/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(218701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737406219/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737406219/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1750904907/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(70676529/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1750904907/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(70676529/500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(218701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737406219/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737406219/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1750904907/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(70676529/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1750904907/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(70676529/500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(218701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737406219/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737406219/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((16608203/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(29528077/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((180474751/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(40108737/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((180474751/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(40108737/1250000000 : ℝ) :=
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
    have hz : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1750904907/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(70676529/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1750904907/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(70676529/500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(218701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737406219/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737406219/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(218701/300000:ℚ), (293501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(218701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737406219/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737406219/5000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(59531859/500000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((180474751/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(40108737/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((16608203/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(29528077/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((180474751/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(40108737/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((180474751/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(40108737/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((180474751/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(40108737/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (112799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((16608203/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(29528077/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((110808759/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(110808759/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((110808759/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(110808759/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(243499/300000:ℚ), (444299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(243499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((110808759/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((110808759/2500000000:ℚ):ℚ):ℝ)≤(110808759/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain7 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((2/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 7 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 7 r j:ℝ)≤g := by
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
    have hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(213701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347907531/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347907531/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(213701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347907531/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347907531/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((418446169/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(675635157/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((418446169/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(675635157/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(213701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347907531/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347907531/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((418446169/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(675635157/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((418446169/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(675635157/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(213701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347907531/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347907531/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((42720119/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(75953007/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((419833683/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(186607807/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((419833683/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(186607807/5000000000 : ℝ) :=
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
    have hz : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((418446169/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(675635157/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((418446169/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(675635157/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(213701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347907531/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347907531/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(213701/300000:ℚ), (298501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(213701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((347907531/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((347907531/2500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(280870727/2500000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((419833683/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(186607807/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((42720119/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(75953007/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((419833683/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(186607807/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((419833683/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(186607807/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((419833683/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(186607807/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (122299/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((42720119/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(75953007/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(229499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((15099193/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((15099193/400000000:ℚ):ℚ):ℝ)≤(15099193/400000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(229499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((15099193/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((15099193/400000000:ℚ):ℚ):ℝ)≤(15099193/400000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(229499/300000:ℚ), (458299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(229499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((15099193/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((15099193/400000000:ℚ):ℚ):ℝ)≤(15099193/400000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain8 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((3/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 8 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 8 r j:ℝ)≤g := by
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
    have hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(69567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(69567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((80052657/500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(258510621/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((80052657/500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(258510621/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(69567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((80052657/500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(258510621/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((80052657/500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(258510621/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(69567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1354599/125000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(48167407/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((60642003/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(53908353/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((60642003/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(53908353/1250000000 : ℝ) :=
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
    have hz : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((80052657/500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(258510621/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((80052657/500000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(258510621/2000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(69567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(69567/100000:ℚ), (101167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(69567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1310828413/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1058250531/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((60642003/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(53908353/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1354599/125000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(48167407/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((60642003/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(53908353/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((60642003/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(53908353/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((60642003/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(53908353/1250000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (43933/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((1354599/125000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(48167407/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(71833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((159705469/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(159705469/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(71833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((159705469/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(159705469/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(71833/100000:ℚ), (157433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(71833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((159705469/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((159705469/5000000000:ℚ):ℚ):ℝ)≤(159705469/5000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell19Weight48First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (141299/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (141299/300000 : ℝ)
  have h2 : (⟨(141299/300000:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (141299/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10230359088137/2000000000000:ℚ), (130053407320759/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) (right:=powerIntervalFromScaled (23/10:ℚ) (129620837625662,130053407320759)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10230359088137/2000000000000:ℚ), (130053407320761/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55039331894177/10000000000000:ℚ), (70228839953211/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(983773064169/10000000000000:ℚ), (986740277717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) (right:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(250616188097/625000000000:ℚ), (2012950166543/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(51013431561091/10000000000000:ℚ), (13644782089687/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (51013431561091/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight48Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((141299/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (141299/300000 : ℝ)
  have h0 : (⟨(141299/300000:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (141299/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(983773064169/10000000000000:ℚ), (986740277717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) (right:=powerIntervalFromScaled (141299/300000:ℚ) (983773064169,986740277717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(983773064169/10000000000000:ℚ), (986740277719/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(211707963409/2000000000000:ℚ), (1065679499937/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10230359088137/2000000000000:ℚ), (10252096218851/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) (right:=powerIntervalFromScaled (17/10:ℚ) (51151795440685,51260481094255)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(26061839777029/1250000000000:ℚ), (209142762864561/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-52021055761879/2500000000000:ℚ), (-41485807743259/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-41485807743259/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight48Data : MinorBoxPowers := ⟨⟨(983773064169,986740277717),(983773064169,986740277717)⟩,⟨(51151795440685,51260481094255),(51151795440685,51260481094255)⟩,⟨(0,2),(0,2)⟩,⟨(7865821656434,7872818300194),(7865821656434,7872818300194)⟩,⟨(158902122679590,159012943180971),(159472508418457,159583870854066)⟩⟩

theorem minor300Cell19Weight48 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(99090159/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight48First p hp y hy)
  have boundY : minorWeight p (141299/300000 : ℝ) y (0 : ℝ)≤minorWeight p (141299/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (141299/300000 : ℝ) y,minorWeight_swap p (141299/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(141299/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (141299/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight48Data.range (RatInterval.point (141299/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((99090159/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight49Corner0 : MinorBoxPowers := ⟨⟨(2935128048173,2939804470632),(2935128048173,2939804470632)⟩,⟨(2935128048173,2939804470632),(2935128048173,2939804470632)⟩,⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(4232992932434,4246492195421),(4232992932434,4246492195421)⟩,⟨(148433561961053,148534529804734),(148904750790110,149006158192232)⟩⟩
private theorem minor300Cell19Weight49Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (134322071/5000000000 : ℝ)≤minorWeight p (201499/300000 : ℝ) (201499/300000 : ℝ) (486299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (201499/300000:ℚ))
    (RatInterval.point_contains (201499/300000:ℚ)) (RatInterval.point_contains (486299/300000:ℚ))
  have h0 : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight49Corner0.range
    (RatInterval.point (201499/300000:ℚ)) (RatInterval.point (201499/300000:ℚ))
    (RatInterval.point (486299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight49Corner1 : MinorBoxPowers := ⟨⟨(2935128048173,2939804470632),(2935128048173,2939804470632)⟩,⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(10958237989861,10961966315412),(10958237989861,10961966315412)⟩,⟨(406218748315504,406598240734054),(407528015093905,407909061515147)⟩⟩
private theorem minor300Cell19Weight49Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (134322071/5000000000 : ℝ)≤minorWeight p (201499/300000 : ℝ) (486299/300000 : ℝ) (486299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (201499/300000:ℚ))
    (RatInterval.point_contains (486299/300000:ℚ)) (RatInterval.point_contains (486299/300000:ℚ))
  have h0 : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight49Corner1.range
    (RatInterval.point (201499/300000:ℚ)) (RatInterval.point (486299/300000:ℚ))
    (RatInterval.point (486299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight49Corner2 : MinorBoxPowers := ⟨⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(2935128048173,2939804470632),(2935128048173,2939804470632)⟩,⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(10958237989861,10961966315412),(10958237989861,10961966315412)⟩,⟨(406218748315504,406598240734054),(407528015093905,407909061515147)⟩⟩
private theorem minor300Cell19Weight49Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (134322071/5000000000 : ℝ)≤minorWeight p (486299/300000 : ℝ) (201499/300000 : ℝ) (486299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (486299/300000:ℚ))
    (RatInterval.point_contains (201499/300000:ℚ)) (RatInterval.point_contains (486299/300000:ℚ))
  have h0 : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight49Corner2.range
    (RatInterval.point (486299/300000:ℚ)) (RatInterval.point (201499/300000:ℚ))
    (RatInterval.point (486299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight49Corner3 : MinorBoxPowers := ⟨⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(44186520759600,44271978930293),(44186520759600,44271978930293)⟩,⟨(28278158610998,28387646144984),(28278158610998,28387646144984)⟩,⟨(758453674703059,759281724767546),(760912148905500,761743504442328)⟩⟩
private theorem minor300Cell19Weight49Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (134322071/5000000000 : ℝ)≤minorWeight p (486299/300000 : ℝ) (486299/300000 : ℝ) (486299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (486299/300000:ℚ))
    (RatInterval.point_contains (486299/300000:ℚ)) (RatInterval.point_contains (486299/300000:ℚ))
  have h0 : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight49Corner3.range
    (RatInterval.point (486299/300000:ℚ)) (RatInterval.point (486299/300000:ℚ))
    (RatInterval.point (486299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight49 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (134322071/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight49Corner0Sound p hp) (minor300Cell19Weight49Corner1Sound p hp) (minor300Cell19Weight49Corner2Sound p hp) (minor300Cell19Weight49Corner3Sound p hp)

private def minor300Cell19Weight50Corner0 : MinorBoxPowers := ⟨⟨(2811400372484,2816037169421),(2811400372484,2816037169421)⟩,⟨(5738446598518,5742587199981),(5738446598518,5742587199981)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(5274563139318,5287074551852),(5274563139318,5287074551852)⟩,⟨(44996937683384,45014000441803),(45053914364314,45071013105247)⟩⟩
private theorem minor300Cell19Weight50Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (467152291/5000000000 : ℝ)≤minorWeight p (198701/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (198701/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((467152291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight50Corner0.range
    (RatInterval.point (198701/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight50Corner1 : MinorBoxPowers := ⟨⟨(2811400372484,2816037169421),(2811400372484,2816037169421)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(7557829691876,7565671535245),(7557829691876,7565671535245)⟩,⟨(80755943525805,80798476796568),(80849961447583,80892567962607)⟩⟩
private theorem minor300Cell19Weight50Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (467152291/5000000000 : ℝ)≤minorWeight p (198701/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (198701/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((467152291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight50Corner1.range
    (RatInterval.point (198701/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight50Corner2 : MinorBoxPowers := ⟨⟨(11450012758997,11452029058201),(11450012758997,11452029058201)⟩,⟨(5738446598518,5742587199981),(5738446598518,5742587199981)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(8631146404711,8635853508915),(8631146404711,8635853508915)⟩,⟨(74562535433609,74600306172028),(74622501548181,74660317793133)⟩⟩
private theorem minor300Cell19Weight50Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (467152291/5000000000 : ℝ)≤minorWeight p (313501/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (313501/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((467152291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight50Corner2.range
    (RatInterval.point (313501/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight50Corner3 : MinorBoxPowers := ⟨⟨(11450012758997,11452029058201),(11450012758997,11452029058201)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(12357690521320,12367419414550),(12357690521320,12367419414550)⟩,⟨(117070036290669,117142660599397),(117167392238827,117240101508885)⟩⟩
private theorem minor300Cell19Weight50Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (467152291/5000000000 : ℝ)≤minorWeight p (313501/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (313501/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((467152291/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight50Corner3.range
    (RatInterval.point (313501/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight50 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (467152291/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight50Corner0Sound p hp) (minor300Cell19Weight50Corner1Sound p hp) (minor300Cell19Weight50Corner2Sound p hp) (minor300Cell19Weight50Corner3Sound p hp)

private def minor300Cell19Weight51Corner0 : MinorBoxPowers := ⟨⟨(5738446598518,5742587199981),(5738446598518,5742587199981)⟩,⟨(5738446598518,5742587199981),(5738446598518,5742587199981)⟩,⟨(11450012758997,11452029058201),(11450012758997,11452029058201)⟩,⟨(6773962483488,6783741575322),(6773962483488,6783741575322)⟩,⟨(40136868331671,40150931307502),(40167066824149,40181147998673)⟩⟩
private theorem minor300Cell19Weight51Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592416587/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (313501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (313501/300000:ℚ))
  have h0 : (((592416587/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (313501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight51Corner1 : MinorBoxPowers := ⟨⟨(5738446598518,5742587199981),(5738446598518,5742587199981)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(11450012758997,11452029058201),(11450012758997,11452029058201)⟩,⟨(9706292907508,9707364637198),(9706292907508,9707364637198)⟩,⟨(74562535433609,74600306172028),(74622501548181,74660317793133)⟩⟩
private theorem minor300Cell19Weight51Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592416587/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (313501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (313501/300000:ℚ))
  have h0 : (((592416587/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (313501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight51Corner2 : MinorBoxPowers := ⟨⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(5738446598518,5742587199981),(5738446598518,5742587199981)⟩,⟨(11450012758997,11452029058201),(11450012758997,11452029058201)⟩,⟨(9706292907508,9707364637198),(9706292907508,9707364637198)⟩,⟨(74562535433609,74600306172028),(74622501548181,74660317793133)⟩⟩
private theorem minor300Cell19Weight51Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592416587/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (313501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (313501/300000:ℚ))
  have h0 : (((592416587/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (313501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight51Corner3 : MinorBoxPowers := ⟨⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(15996263387117,16006038239399),(15996263387117,16006038239399)⟩,⟨(11450012758997,11452029058201),(11450012758997,11452029058201)⟩,⟨(13890996163872,13907978120045),(13890996163872,13907978120045)⟩,⟨(117070036290669,117142660599397),(117167392238827,117240101508885)⟩⟩
private theorem minor300Cell19Weight51Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (592416587/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (313501/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (313501/300000:ℚ))
  have h0 : (((592416587/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (313501/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight51 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (592416587/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight51Corner0Sound p hp) (minor300Cell19Weight51Corner1Sound p hp) (minor300Cell19Weight51Corner2Sound p hp) (minor300Cell19Weight51Corner3Sound p hp)

private theorem minor300Cell19Weight52First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (150799/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (150799/300000 : ℝ)
  have h2 : (⟨(150799/300000:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (150799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1205393064493/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2421284765999/500000000000:ℚ), (4852513263547/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) (right:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2421284765999/500000000000:ℚ), (49730525699963/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26053024082149/5000000000000:ℚ), (53708967755961/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1202081178171/10000000000000:ℚ), (1205393064493/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) (right:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(306230180139/625000000000:ℚ), (1229500925783/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23594022230583/5000000000000:ℚ), (48809284873737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23594022230583/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight52Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((150799/300000 : ℝ)^p+(167/100 : ℝ)^p) (150799/300000 : ℝ) := by
  let v0 : ℝ := (150799/300000 : ℝ)
  have h0 : (⟨(150799/300000:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (150799/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1202081178171/10000000000000:ℚ), (1205393064493/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) (right:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2421284765999/500000000000:ℚ), (4852513263547/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) (right:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49627776498151/10000000000000:ℚ), (49730525699963/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5339948751201/1000000000000:ℚ), (53708967755961/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(306230180139/625000000000:ℚ), (1229500925783/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(24240741904439/5000000000000:ℚ), (48809284873737/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (24240741904439/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight52Data : MinorBoxPowers := ⟨⟨(1202081178171,1205393064493),(1202081178171,1205393064493)⟩,⟨(1202081178171,1205393064493),(1202081178171,1205393064493)⟩,⟨(48425695319980,48525132635470),(48425695319980,48525132635470)⟩,⟨(2263386737807,2275875754414),(2263386737807,2275875754414)⟩,⟨(152293118452085,152397697772663),(152825732488413,152930812140504)⟩⟩

theorem minor300Cell19Weight52 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(74720243/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight52First p hp y hy)
  have boundY : minorWeight p (150799/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (150799/300000 : ℝ) (150799/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (150799/300000 : ℝ) y,minorWeight_swap p (150799/300000 : ℝ) (150799/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(150799/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (150799/300000:ℚ)) (RatInterval.point_contains (150799/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor300Cell19Weight52Data.range (RatInterval.point (150799/300000:ℚ)) (RatInterval.point (150799/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((74720243/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight53First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (150799/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (150799/300000 : ℝ)
  have h2 : (⟨(150799/300000:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (150799/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2421284765999/500000000000:ℚ), (13534936941567/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) (right:=powerIntervalFromScaled (233/100:ℚ) (134892192328490,135349369415670)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2421284765999/500000000000:ℚ), (16918671176959/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26053024082149/5000000000000:ℚ), (73088659484463/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1202081178171/10000000000000:ℚ), (1205393064493/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) (right:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(306230180139/625000000000:ℚ), (1229500925783/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23594022230583/5000000000000:ℚ), (70638818043351/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23594022230583/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight53Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((150799/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (150799/300000 : ℝ)
  have h0 : (⟨(150799/300000:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (150799/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1202081178171/10000000000000:ℚ), (1205393064493/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) (right:=powerIntervalFromScaled (150799/300000:ℚ) (1202081178171,1205393064493)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1202081178171/10000000000000:ℚ), (241078612899/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1293439347711/10000000000000:ℚ), (260364901931/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2421284765999/500000000000:ℚ), (4852513263547/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) (right:=powerIntervalFromScaled (167/100:ℚ) (48425695319980,48525132635470)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(98691567062119/5000000000000:ℚ), (98991270576359/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-196689101805007/10000000000000:ℚ), (-196081309614583/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-196081309614583/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight53Data : MinorBoxPowers := ⟨⟨(1202081178171,1205393064493),(1202081178171,1205393064493)⟩,⟨(48425695319980,48525132635470),(48425695319980,48525132635470)⟩,⟨(0,2),(0,2)⟩,⟨(8277766512153,8283563342512),(8277766512153,8283563342512)⟩,⟨(146309058658011,146408049318403),(146816770891358,146916233353973)⟩⟩

theorem minor300Cell19Weight53 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(17692777/312500000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight53First p hp y hy)
  have boundY : minorWeight p (150799/300000 : ℝ) y (0 : ℝ)≤minorWeight p (150799/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (150799/300000 : ℝ) y,minorWeight_swap p (150799/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(150799/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (150799/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight53Data.range (RatInterval.point (150799/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((17692777/312500000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight54Corner0 : MinorBoxPowers := ⟨⟨(2351274421557,2355699059702),(2351274421557,2355699059702)⟩,⟨(2351274421557,2355699059702),(2351274421557,2355699059702)⟩,⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(3623229422432,3636878669845),(3623229422432,3636878669845)⟩,⟨(162927491771609,163042147788620),(163482663321845,163597850309420)⟩⟩
private theorem minor300Cell19Weight54Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (221471701/10000000000 : ℝ)≤minorWeight p (187499/300000 : ℝ) (187499/300000 : ℝ) (500299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (187499/300000:ℚ))
    (RatInterval.point_contains (187499/300000:ℚ)) (RatInterval.point_contains (500299/300000:ℚ))
  have h0 : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight54Corner0.range
    (RatInterval.point (187499/300000:ℚ)) (RatInterval.point (187499/300000:ℚ))
    (RatInterval.point (500299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight54Corner1 : MinorBoxPowers := ⟨⟨(2351274421557,2355699059702),(2351274421557,2355699059702)⟩,⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(10455697823661,10457430036393),(10455697823661,10457430036393)⟩,⟨(463469254772478,463917649494073),(465056909513853,465507241535205)⟩⟩
private theorem minor300Cell19Weight54Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (221471701/10000000000 : ℝ)≤minorWeight p (187499/300000 : ℝ) (500299/300000 : ℝ) (500299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (187499/300000:ℚ))
    (RatInterval.point_contains (500299/300000:ℚ)) (RatInterval.point_contains (500299/300000:ℚ))
  have h0 : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight54Corner1.range
    (RatInterval.point (187499/300000:ℚ)) (RatInterval.point (500299/300000:ℚ))
    (RatInterval.point (500299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight54Corner2 : MinorBoxPowers := ⟨⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(2351274421557,2355699059702),(2351274421557,2355699059702)⟩,⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(10455697823661,10457430036393),(10455697823661,10457430036393)⟩,⟨(463469254772478,463917649494073),(465056909513853,465507241535205)⟩⟩
private theorem minor300Cell19Weight54Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (221471701/10000000000 : ℝ)≤minorWeight p (500299/300000 : ℝ) (187499/300000 : ℝ) (500299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (500299/300000:ℚ))
    (RatInterval.point_contains (187499/300000:ℚ)) (RatInterval.point_contains (500299/300000:ℚ))
  have h0 : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight54Corner2.range
    (RatInterval.point (500299/300000:ℚ)) (RatInterval.point (187499/300000:ℚ))
    (RatInterval.point (500299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight54Corner3 : MinorBoxPowers := ⟨⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(48217576387217,48316315744139),(48217576387217,48316315744139)⟩,⟨(30059187260281,30182422975741),(30059187260281,30182422975741)⟩,⟨(877877549364327,878868376303608),(880890613129868,881885602484815)⟩⟩
private theorem minor300Cell19Weight54Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (221471701/10000000000 : ℝ)≤minorWeight p (500299/300000 : ℝ) (500299/300000 : ℝ) (500299/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (500299/300000:ℚ))
    (RatInterval.point_contains (500299/300000:ℚ)) (RatInterval.point_contains (500299/300000:ℚ))
  have h0 : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight54Corner3.range
    (RatInterval.point (500299/300000:ℚ)) (RatInterval.point (500299/300000:ℚ))
    (RatInterval.point (500299/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight54 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (221471701/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight54Corner0Sound p hp) (minor300Cell19Weight54Corner1Sound p hp) (minor300Cell19Weight54Corner2Sound p hp) (minor300Cell19Weight54Corner3Sound p hp)

private def minor300Cell19Weight55Corner0 : MinorBoxPowers := ⟨⟨(2599157954090,2603710116416),(2599157954090,2603710116416)⟩,⟨(5426835600442,5431145153165),(5426835600442,5431145153165)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(5031881642760,5044697385376),(5031881642760,5044697385376)⟩,⟨(45360404565903,45377697176023),(45421660957468,45438992377826)⟩⟩
private theorem minor300Cell19Weight55Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (875856267/10000000000 : ℝ)≤minorWeight p (64567/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (64567/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((875856267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight55Corner0.range
    (RatInterval.point (64567/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight55Corner1 : MinorBoxPowers := ⟨⟨(2599157954090,2603710116416),(2599157954090,2603710116416)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(7454937805940,7463051768389),(7454937805940,7463051768389)⟩,⟨(84964571161793,85010409725864),(85070073286022,85115995394248)⟩⟩
private theorem minor300Cell19Weight55Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (875856267/10000000000 : ℝ)≤minorWeight p (64567/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (64567/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((875856267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight55Corner1.range
    (RatInterval.point (64567/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight55Corner2 : MinorBoxPowers := ⟨⟨(12021089815508,12023967678985),(12021089815508,12023967678985)⟩,⟨(5426835600442,5431145153165),(5426835600442,5431145153165)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(8609693076246,8614467882195),(8609693076246,8614467882195)⟩,⟨(77986210914328,78026598965056),(78055991572369,78096433368688)⟩⟩
private theorem minor300Cell19Weight55Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (875856267/10000000000 : ℝ)≤minorWeight p (106167/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (106167/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((875856267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight55Corner2.range
    (RatInterval.point (106167/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight55Corner3 : MinorBoxPowers := ⟨⟨(12021089815508,12023967678985),(12021089815508,12023967678985)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(12744118199896,12755611313715),(12744118199896,12755611313715)⟩,⟨(125563534095036,125643645603011),(125679235660061,125759450185223)⟩⟩
private theorem minor300Cell19Weight55Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (875856267/10000000000 : ℝ)≤minorWeight p (106167/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (106167/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((875856267/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight55Corner3.range
    (RatInterval.point (106167/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight55 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (875856267/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight55Corner0Sound p hp) (minor300Cell19Weight55Corner1Sound p hp) (minor300Cell19Weight55Corner2Sound p hp) (minor300Cell19Weight55Corner3Sound p hp)

private def minor300Cell19Weight56Corner0 : MinorBoxPowers := ⟨⟨(5426835600442,5431145153165),(5426835600442,5431145153165)⟩,⟨(5426835600442,5431145153165),(5426835600442,5431145153165)⟩,⟨(12021089815508,12023967678985),(12021089815508,12023967678985)⟩,⟨(6513852514914,6524202169509),(6513852514914,6524202169509)⟩,⟨(39984088440704,39998059433830),(40017753327832,40031744576621)⟩⟩
private theorem minor300Cell19Weight56Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135401463/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (106167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (106167/100000:ℚ))
  have h0 : (((1135401463/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (106167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight56Corner1 : MinorBoxPowers := ⟨⟨(5426835600442,5431145153165),(5426835600442,5431145153165)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(12021089815508,12023967678985),(12021089815508,12023967678985)⟩,⟨(9650538073689,9651809577246),(9650538073689,9651809577246)⟩,⟨(77986210914328,78026598965056),(78055991572369,78096433368688)⟩⟩
private theorem minor300Cell19Weight56Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135401463/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (106167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (106167/100000:ℚ))
  have h0 : (((1135401463/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (106167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight56Corner2 : MinorBoxPowers := ⟨⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(5426835600442,5431145153165),(5426835600442,5431145153165)⟩,⟨(12021089815508,12023967678985),(12021089815508,12023967678985)⟩,⟨(9650538073689,9651809577246),(9650538073689,9651809577246)⟩,⟨(77986210914328,78026598965056),(78055991572369,78096433368688)⟩⟩
private theorem minor300Cell19Weight56Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135401463/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (106167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (106167/100000:ℚ))
  have h0 : (((1135401463/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (106167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight56Corner3 : MinorBoxPowers := ⟨⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(16638303977195,16649323142617),(16638303977195,16649323142617)⟩,⟨(12021089815508,12023967678985),(12021089815508,12023967678985)⟩,⟨(14278746380789,14297665613168),(14278746380789,14297665613168)⟩,⟨(125563534095036,125643645603011),(125679235660061,125759450185223)⟩⟩
private theorem minor300Cell19Weight56Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135401463/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (106167/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (106167/100000:ℚ))
  have h0 : (((1135401463/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (106167/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight56 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1135401463/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight56Corner0Sound p hp) (minor300Cell19Weight56Corner1Sound p hp) (minor300Cell19Weight56Corner2Sound p hp) (minor300Cell19Weight56Corner3Sound p hp)

private theorem minor300Cell19Weight57First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (53433/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (53433/100000 : ℝ)
  have h2 : (⟨(53433/100000:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (53433/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (727297686107/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(22899694098387/5000000000000:ℚ), (45890105062639/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) (right:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(22899694098387/5000000000000:ℚ), (47344700434853/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3080008856233/625000000000:ℚ), (25566138234821/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1450953317339/10000000000000:ℚ), (727297686107/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) (right:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5914085721473/10000000000000:ℚ), (2967374559317/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(21672696290547/5000000000000:ℚ), (45218190748169/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (21672696290547/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight57Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((53433/100000 : ℝ)^p+(41/25 : ℝ)^p) (53433/100000 : ℝ) := by
  let v0 : ℝ := (53433/100000 : ℝ)
  have h0 : (⟨(53433/100000:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (53433/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1450953317339/10000000000000:ℚ), (727297686107/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) (right:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(22899694098387/5000000000000:ℚ), (45890105062639/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) (right:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47250341514113/10000000000000:ℚ), (47344700434853/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10168273493837/2000000000000:ℚ), (25566138234821/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5914085721473/10000000000000:ℚ), (2967374559317/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(44906618350551/10000000000000:ℚ), (45218190748169/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (44906618350551/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell19Weight57Data : MinorBoxPowers := ⟨⟨(1450953317339,1454595372214),(1450953317339,1454595372214)⟩,⟨(1450953317339,1454595372214),(1450953317339,1454595372214)⟩,⟨(45799388196774,45890105062639),(45799388196774,45890105062639)⟩,⟨(2582668383758,2595650228440),(2582668383758,2595650228440)⟩,⟨(141763130714085,141857916969871),(142241251310758,142336478056580)⟩⟩

theorem minor300Cell19Weight57 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(91548847/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight57First p hp y hy)
  have boundY : minorWeight p (53433/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (53433/100000 : ℝ) (53433/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (53433/100000 : ℝ) y,minorWeight_swap p (53433/100000 : ℝ) (53433/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(53433/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell19Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (53433/100000:ℚ)) (RatInterval.point_contains (53433/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor300Cell19Weight57Data.range (RatInterval.point (53433/100000:ℚ)) (RatInterval.point (53433/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((91548847/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell19Weight58First (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (53433/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (53433/100000 : ℝ)
  have h2 : (⟨(53433/100000:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (53433/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(22899694098387/5000000000000:ℚ), (140789079399047/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) (right:=powerIntervalFromScaled (59/25:ℚ) (140306348163731,140789079399047)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(22899694098387/5000000000000:ℚ), (140789079399049/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3080008856233/625000000000:ℚ), (152052205750973/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1450953317339/10000000000000:ℚ), (727297686107/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) (right:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5914085721473/10000000000000:ℚ), (2967374559317/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(21672696290547/5000000000000:ℚ), (292276240059/20000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (21672696290547/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell19Weight58Second (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((53433/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (53433/100000 : ℝ)
  have h0 : (⟨(53433/100000:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (53433/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(269/250:ℚ), (27/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1019/250:ℚ), (102/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1450953317339/10000000000000:ℚ), (727297686107/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) (right:=powerIntervalFromScaled (53433/100000:ℚ) (1450953317339,1454595372214)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1450953317339/10000000000000:ℚ), (181824421527/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(97576610591/625000000000:ℚ), (785481500997/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(22899694098387/5000000000000:ℚ), (45890105062639/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) (right:=powerIntervalFromScaled (41/25:ℚ) (45799388196774,45890105062639)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(3733566125801/200000000000:ℚ), (11701976790973/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-5802200090191/312500000000:ℚ), (-23138417911007/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-23138417911007/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell19Weight58Data : MinorBoxPowers := ⟨⟨(1450953317339,1454595372214),(1450953317339,1454595372214)⟩,⟨(45799388196774,45890105062639),(45799388196774,45890105062639)⟩,⟨(0,2),(0,2)⟩,⟨(8670929974583,8675511010356),(8670929974583,8675511010356)⟩,⟨(134760470967325,134848853059751),(135211518759426,135300310633296)⟩⟩

theorem minor300Cell19Weight58 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(128754537/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell19Weight58First p hp y hy)
  have boundY : minorWeight p (53433/100000 : ℝ) y (0 : ℝ)≤minorWeight p (53433/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (53433/100000 : ℝ) y,minorWeight_swap p (53433/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(53433/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell19Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell19Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (53433/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell19Weight58Data.range (RatInterval.point (53433/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((128754537/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell19Weight59Corner0 : MinorBoxPowers := ⟨⟨(1851404101412,1855463940545),(1851404101412,1855463940545)⟩,⟨(1851404101412,1855463940545),(1851404101412,1855463940545)⟩,⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(3064076174836,3077528986631),(3064076174836,3077528986631)⟩,⟨(180151880191591,180283224392812),(180804313377935,180936298132892)⟩⟩
private theorem minor300Cell19Weight59Corner0Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (21168197/1250000000 : ℝ)≤minorWeight p (57833/100000 : ℝ) (57833/100000 : ℝ) (171433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (57833/100000:ℚ))
    (RatInterval.point_contains (57833/100000:ℚ)) (RatInterval.point_contains (171433/100000:ℚ))
  have h0 : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight59Corner0.range
    (RatInterval.point (57833/100000:ℚ)) (RatInterval.point (57833/100000:ℚ))
    (RatInterval.point (171433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight59Corner1 : MinorBoxPowers := ⟨⟨(1851404101412,1855463940545),(1851404101412,1855463940545)⟩,⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(9907675138900,9908015505302),(9907675138900,9908015505302)⟩,⟨(528404976855718,528933677842633),(530317152147639,530848249751148)⟩⟩
private theorem minor300Cell19Weight59Corner1Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (21168197/1250000000 : ℝ)≤minorWeight p (57833/100000 : ℝ) (171433/100000 : ℝ) (171433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (57833/100000:ℚ))
    (RatInterval.point_contains (171433/100000:ℚ)) (RatInterval.point_contains (171433/100000:ℚ))
  have h0 : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight59Corner1.range
    (RatInterval.point (57833/100000:ℚ)) (RatInterval.point (171433/100000:ℚ))
    (RatInterval.point (171433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight59Corner2 : MinorBoxPowers := ⟨⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(1851404101412,1855463940545),(1851404101412,1855463940545)⟩,⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(9907675138900,9908015505302),(9907675138900,9908015505302)⟩,⟨(528404976855718,528933677842633),(530317152147639,530848249751148)⟩⟩
private theorem minor300Cell19Weight59Corner2Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (21168197/1250000000 : ℝ)≤minorWeight p (171433/100000 : ℝ) (57833/100000 : ℝ) (171433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (171433/100000:ℚ))
    (RatInterval.point_contains (57833/100000:ℚ)) (RatInterval.point_contains (171433/100000:ℚ))
  have h0 : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight59Corner2.range
    (RatInterval.point (171433/100000:ℚ)) (RatInterval.point (57833/100000:ℚ))
    (RatInterval.point (171433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell19Weight59Corner3 : MinorBoxPowers := ⟨⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(52489743654714,52603038324029),(52489743654714,52603038324029)⟩,⟨(31898569170197,32036418501640),(31898569170197,32036418501640)⟩,⟨(1012012896213219,1013191431485854),(1015674123816854,1016857848412634)⟩⟩
private theorem minor300Cell19Weight59Corner3Sound (p : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) :
    (21168197/1250000000 : ℝ)≤minorWeight p (171433/100000 : ℝ) (171433/100000 : ℝ) (171433/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell19Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (171433/100000:ℚ))
    (RatInterval.point_contains (171433/100000:ℚ)) (RatInterval.point_contains (171433/100000:ℚ))
  have h0 : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell19Weight59Corner3.range
    (RatInterval.point (171433/100000:ℚ)) (RatInterval.point (171433/100000:ℚ))
    (RatInterval.point (171433/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell19Weight59 (p x y z : ℝ) (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (21168197/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell19Weight59Corner0Sound p hp) (minor300Cell19Weight59Corner1Sound p hp) (minor300Cell19Weight59Corner2Sound p hp) (minor300Cell19Weight59Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell19CertifiedGain9 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 9 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 9 r j:ℝ)≤g := by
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
    have hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(203701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(203701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((191552829/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(618573357/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((191552829/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(618573357/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(203701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((191552829/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(618573357/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((191552829/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(618573357/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(203701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((33936289/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(120672099/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((139334291/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(99090159/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((139334291/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(99090159/2000000000 : ℝ) :=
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
    have hz : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((191552829/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(618573357/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((191552829/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(618573357/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(203701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(203701/300000:ℚ), (308501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(203701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1232654869/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(99513991/1000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((139334291/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(99090159/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((33936289/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(120672099/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((139334291/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(99090159/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((139334291/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(99090159/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((139334291/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(99090159/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (141299/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((33936289/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(120672099/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(201499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((134322071/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(134322071/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(201499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((134322071/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(134322071/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(201499/300000:ℚ), (486299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(201499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((134322071/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((134322071/5000000000:ℚ):ℚ):ℝ)≤(134322071/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain10 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((11/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 10 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 10 r j:ℝ)≤g := by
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
    have hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(198701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((144662459/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((144662459/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(198701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((144662459/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((144662459/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1467623161/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(592416587/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1467623161/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(592416587/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(198701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((144662459/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((144662459/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1467623161/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(592416587/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1467623161/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(592416587/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(198701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((144662459/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((144662459/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((8405349/500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(74720243/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((636888571/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(17692777/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((636888571/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(17692777/312500000 : ℝ) :=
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
    have hz : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1467623161/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(592416587/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1467623161/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(592416587/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(198701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((144662459/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((144662459/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(198701/300000:ℚ), (313501/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(198701/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((144662459/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((144662459/1250000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(467152291/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((636888571/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(17692777/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((8405349/500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(74720243/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((636888571/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(17692777/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((636888571/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(17692777/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((636888571/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(17692777/312500000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (150799/300000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((8405349/500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(74720243/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(187499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((221471701/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(221471701/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(187499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((221471701/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(221471701/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(187499/300000:ℚ), (500299/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(187499/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((221471701/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((221471701/10000000000:ℚ):ℚ):ℝ)≤(221471701/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell19CertifiedGain11 {p t s : ℝ} {X : Triple}
    (hp : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (699585919/625000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(11249092117/10000000000 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell19CertifiedGain 11 r j:ℝ) else (moving300BernsteinCell19CertifiedGain 11 r j:ℝ)≤g := by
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
    have hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(64567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(64567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1406393339/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1135401463/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1406393339/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1135401463/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(64567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1406393339/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1135401463/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1406393339/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1135401463/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(64567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((205968283/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(91548847/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22630807/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(128754537/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22630807/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(128754537/2000000000 : ℝ) :=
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
    have hz : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1406393339/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (387085919/312500000 : ℝ)*(1135401463/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1406393339/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(1135401463/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(64567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(64567/100000:ℚ), (106167/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(64567/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1084901209/10000000000:ℚ):ℚ):ℝ)≤(387085919/312500000 : ℝ)*(875856267/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22630807/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(128754537/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((205968283/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(91548847/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((22630807/312500000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(128754537/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((22630807/312500000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(128754537/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((22630807/312500000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(128754537/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (53433/100000:ℚ)⟩ : RatInterval).Contains y :=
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
    have bound := minor300Cell19Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((205968283/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(11249092117/10000000000 : ℝ)*(91548847/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(57833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((21168197/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(21168197/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(57833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((21168197/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(21168197/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(57833/100000:ℚ), (171433/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(57833/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell19Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((21168197/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((21168197/1250000000:ℚ):ℚ):ℝ)≤(21168197/1250000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300Cell19Closed {p : ℝ} (hpI : (⟨(769/250:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (X : Triple) (hBox : ClosedCyclicBox (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) X)
    (hMean : averageOffDiagonal X=1) : 0≤tripleDeficit p (cyclicConstant p) X := by
  obtain ⟨t, ht, hMax, hLo, hHi⟩ := contact300Cell19 p hpI
  have hp₂ : 2<p := (show (2:ℝ)<(769/250 : ℝ) by norm_num).trans_le (by simpa using hpI.1)
  have hT : (⟨(84567/100000:ℚ), (86167/100000:ℚ)⟩ : RatInterval).Contains t := by
    constructor
    · simpa using ht.1.le
    · simpa using ht.2.le
  have hTL : (1/2:ℝ)≤t := (show (1/2:ℝ)≤(84567/100000 : ℝ) by norm_num).trans ht.1.le
  have hTU : t<2 := ht.2.trans (by norm_num)
  have tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X :=
    movingTube_of_uniform_box hT hBox (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tubeCast : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have controls := moving300BernsteinCell19CertifiedControls (X-cyclicContact t) (cyclicContact_off_mean hMean t)
  refine movingBernsteinDeficit_nonneg (by decide : 0<12) hp₂
    (by norm_num : (84567/100000 : ℝ)<(86167/100000 : ℝ)) ⟨ht.1.le,ht.2.le⟩ ⟨hTL,hTU.le⟩ hTU hMax X
    (fun i r j ↦ (moving300BernsteinCell19CertifiedGain i r j:ℝ)) (cyclicContact_off_mean hMean t) ?_ ?_
    (by simpa [Rat.cast_div] using controls.1)
    (by simpa [Rat.cast_div] using controls.2.1)
    (by simpa [Rat.cast_div] using controls.2.2)
  · intro s hs r
    exact movingTube_nonzero_along_path hT tubeCast hs
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) r
  intro i s hs r j
  fin_cases i
  · exact moving300BernsteinCell19CertifiedGain0 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(0:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain1 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(1:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain2 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(2:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain3 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(3:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain4 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(4:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain5 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(5:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain6 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(6:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain7 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(7:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain8 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(8:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain9 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(9:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain10 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(10:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell19CertifiedGain11 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(11:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

theorem solution {p : ℝ} (ha : (769/250:ℝ)≤p) (hb : p≤(77/25:ℝ)) (X : Triple)
    (box : ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X)
    (mean : averageOffDiagonal X = 1) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact moving300Cell19Closed ⟨by simpa using ha,by simpa using hb⟩ X box mean

#print axioms solution
