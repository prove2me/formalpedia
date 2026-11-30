-- Prove2me | solution 1 for Hlawka320.advB1Span2p55
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:24:47.644457+00:00
-- url     : https://prove2.me/submissions/2964f9f2-4685-40ca-bfbe-1645da0715dd

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225701506607, 10225701506610), (10452934532226, 10452934532229), (10681686027537, 10681686027540),
  (10911943248178, 10911943248181), (11143693743223, 11143693743226), (11376925344253, 11376925344256), (11611626154994, 11611626154997),
  (11847784541467, 11847784541470), (12085389122630, 12085389122633), (12324428761483, 12324428761486), (12564892556591, 12564892556594),
  (12806769834023, 12806769834026), (13050050139661, 13050050139664), (13294723231870, 13294723231873), (13540779074502, 13540779074505),
  (13788207830218, 13788207830221), (14036999854103, 14036999854106), (14287145687573, 14287145687576), (14538636052532, 14538636052535),
  (14791461845797, 14791461845800), (15045614133744, 15045614133747), (15301084147195, 15301084147198), (15557863276501, 15557863276504),
  (15815943066841, 15815943066844), (16075315213700, 16075315213703), (16335971558540, 16335971558543), (16597904084630, 16597904084633),
  (16861104913051, 16861104913054), (17125566298847, 17125566298850), (17391280627332, 17391280627335), (17658240410529, 17658240410532),
  (17926438283750, 17926438283753), (18195867002297, 18195867002300), (18466519438290, 18466519438293), (18738388577606, 18738388577609),
  (19011467516930, 19011467516933), (19285749460913, 19285749460916), (19561227719428, 19561227719431), (19837895704921, 19837895704924),
  (20115746929860, 20115746929863), (20394775004261, 20394775004264), (20674973633309, 20674973633312), (20956336615054, 20956336615057),
  (21238857838180, 21238857838183), (21522531279856, 21522531279859), (21807351003652, 21807351003655), (22093311157522, 22093311157525),
  (22380405971857, 22380405971860), (22668629757593, 22668629757596), (22957976904383, 22957976904386), (23248441878828, 23248441878831),
  (23540019222758, 23540019222761), (23832703551568, 23832703551571), (24126489552607, 24126489552610), (24421371983613, 24421371983616),
  (24717345671194, 24717345671197), (25014405509358, 25014405509361), (25312546458081, 25312546458084), (25611763541925, 25611763541928),
  (25912051848687, 25912051848690), (26213406528089, 26213406528092), (26515822790515, 26515822790518), (26819295905769, 26819295905772),
  (27123821201876, 27123821201879)
]

def supportGridAdverse375BLower320B1Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B1Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span2N64 : supportGridAdverse375BLower320B1Span2N64.Valid (131/91:ℚ) (131/91:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span2p55_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_0_valid : cap_adv320B1Span2p55_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_1_valid : cap_adv320B1Span2p55_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_2_valid : cap_adv320B1Span2p55_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_3_valid : cap_adv320B1Span2p55_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_4_valid : cap_adv320B1Span2p55_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_5_valid : cap_adv320B1Span2p55_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_6_valid : cap_adv320B1Span2p55_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_7_valid : cap_adv320B1Span2p55_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_8_valid : cap_adv320B1Span2p55_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_9_valid : cap_adv320B1Span2p55_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_10_valid : cap_adv320B1Span2p55_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_11_valid : cap_adv320B1Span2p55_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_12_valid : cap_adv320B1Span2p55_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p55_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p55_0_13_valid : cap_adv320B1Span2p55_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p55_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p55_0 : ChartReplay 64 78 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 154370359462683314396155010689636576912397443472704495530843220336802060894013970878514904846108449094507669187223873072858295217466426326059081891715128926174323210654617354619809053423958066724882093101087901145831699529002899525922139480370879924550583846074024321565101903793674754859186975609781634858725117939325454095375972625132869446202712553983043924534901744866117086295400681562709388117577556708040601186038239969675764544026487088645248944168939447727136531811704036322636217712418613968596788029200342834563786594118913183459941235848721078138487511743227839498432118158070410423408595381867994877857042837627108129554616777129824068029565536754725063866371445146330410388402395849378562752514741635288702117189188649843210095501723664579941970879972362648909613651400453617532218188471365757983456284374027806069066861617042514122768150859326570518309559150332581451220831247458570924242169375539513543876019131442083874661869279375841688270470214465182430014196259490596737121342414398696054227911335800401719689124055551863737575673714312933693866004790005213623876971195122314913430886684083515517341166976015518904499324127490422636054957368388283635255281725939042268365579727799748375248819383538383642793275503197625531226005520440901247964871184806793221773319972836196186344623134778307436120211727467806278532524400289359658391238008598680749038499734020276543195924975484087590501991124605993990331275567747873752433965540260666613025210325561219715294918183748582742617154083453634120335518538370063660112428896548117893366313373943090161461940624694166674108710752491569360587486631449325895666325312392952849339035451335620827953883081525145588857149981146415413364432329851102602288923381650608868071679581920388371169371599986620551264827625630905379365133472338676557228348975290068791348388864379002298860456774688082690696720455773960693904416479104231223526091036796821559228949899947421693668034063009464876519770084017961512604896124719856974751752168158942851337611858781242327062 j.val
  caps := ![cap_adv320B1Span2p55_0_0,cap_adv320B1Span2p55_0_1,cap_adv320B1Span2p55_0_2,cap_adv320B1Span2p55_0_3,cap_adv320B1Span2p55_0_4,cap_adv320B1Span2p55_0_5,cap_adv320B1Span2p55_0_6,cap_adv320B1Span2p55_0_7,cap_adv320B1Span2p55_0_8,cap_adv320B1Span2p55_0_9,cap_adv320B1Span2p55_0_10,cap_adv320B1Span2p55_0_11,cap_adv320B1Span2p55_0_12,cap_adv320B1Span2p55_0_13]
  extra := asRow 0 0

private def leaf_adv320B1Span2p55_0_0 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3546595811430328034802029119527112336332803829630150079457116244736788150596856474409273664551710571301301233266784619536103155404097792963169831246442524310963059821160317460677638579718539441451873157313120653203024728818439700371625300258074752 (-1021213171559159637/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_1 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3523990044344021337147615534491481086226716461844720270055111792960735159463915702541228713356619759401345023404191236144870363054284210216719858345638459483917361089415165017735316225051474824118679373488667726601176595816230338027269718724841602 (-253676003144244295617/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_2 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3506522373082220079952768512083402977665160842345864151843476811275460637289487365018690358610678852279441455261773194980065734253937885739925812491237940509722545561558870023851002425962146491586200084333434456993637533510324952011600048522383490 (-2019348728600838567/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_3 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3457438207199194074347994436260312052493945928993514259543881635277541250202907104539304757181782212718775097571207815054622355954710637814209991338820045206024508683895779522330060503800560067727327330026369513580866237261538416190656423071907968 (-398216391495412401/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_4 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3529051353814822698859488467256116297744591550425315091454141463965550705003843822075313941508771397033220480187034601734411364976262728264241167410325862365651646276867110620476593424777723913999304873843479260664950881464879377361325717024178306 (-1016161373106572913/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_5 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3274609586467669205356071007650003607307333145173764852856855435973669102073218368996303276418209793361938297403988341674030488663921997893419028437816791140567018514593083679560708417282500220725589834281872974372757347327170903115239637206450304 (-1508635166529897/400000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_6 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 2949440919345037090883313635923880341124260816268864195007415181161722682399570104731945229191892322778683971610987650376525176836428104764157017264118689617535310577220931032997709127223304228783638401625933150853896622621998737952264250899886210 (-4246336618666191/1250000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_7 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3535727989781988777623789979867554016485745633004783232384705711598305072917733734666492926321137680257449957108884341021061325250946819536235120126182938856920451175151873024127747319171466305788148433913693969316301968344490688437691402290512002 (-20361677189238267/5000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_8 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3530836610491500999074257571340635548328729358781397260562986061497177398353997141587287492327544460657306544206766994642076239200500510604705413722470841074401079935794079251148462733234525438125228812995572838271432374376635497750256424072163458 (-1016675434949880459/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_9 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3478704458745500876747864437150494918153605681289704799283620355119524443694404008066587900415272318039001337805995669384600354635603342839353427140532347841052918842937863739570292229519014898223020774365689205680570021601542526223916327812915330 (-2003328785724681453/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_10 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 2861357855220988310195050138354206541158180487520201495272625017891001817655467435610005620588562599740390312255717235886630361358531945568558399944906445750297128522888651241584725445893864619560917072125825636828098368718127971703664701060059266 (-1004118310504238586759/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_11 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3041303523446753694928169758573544293976523085099482013454743745774224903426648169050347168013554990016369141489690085435134181974804049196878820384194676932924855190035595750524132460533574239993285824054065912726923030536813544767049057532784770 (-218929600321928457/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_12 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3423619210107538353768991568026232237939749266455373972878464384427666970814610116587016758991626539367532108316462676147915170115794477326463371900358537101970929610238054377417259555171162054526195358813218037817541784347739604353532691552628866 (-123225382114362153/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_13 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 1978825541906619516611105936567817139180254185502981516246502270655436341476380461715498982894615389969242733033662940428850380089307843129753266923838795488204762916322143312837394871815657630219623904701338451824098258730467229335544956647596162 (-1010782729790209969419/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p55_0_14 : ReplayLeaf 78 14 := (decodeReplayLeaf 16 3537111993480781642311920210193056245076516771341754729341458738626352716048463649398232747643972888648659314476684645558374874890335526980971363845720238744949954643868899495750200914900735147217515587531754131946540394242050619551683879948353666 (-1018482365895597266751/250000000000000000000:ℚ) true)

private def tree_adv320B1Span2p55_0 : ChartTree 78 14 :=
  .split 1 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.leaf leaf_adv320B1Span2p55_0_0)
                      (.leaf leaf_adv320B1Span2p55_0_1))
                    (.leaf leaf_adv320B1Span2p55_0_2))
                  (.leaf leaf_adv320B1Span2p55_0_3))
                (.leaf leaf_adv320B1Span2p55_0_4))
              (.leaf leaf_adv320B1Span2p55_0_5))
            (.leaf leaf_adv320B1Span2p55_0_6))
          (.leaf leaf_adv320B1Span2p55_0_7))
        (.leaf leaf_adv320B1Span2p55_0_8))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B1Span2p55_0_9)
            (.leaf leaf_adv320B1Span2p55_0_10))
          (.leaf leaf_adv320B1Span2p55_0_11))
        (.split 1 false
          (.leaf leaf_adv320B1Span2p55_0_12)
          (.leaf leaf_adv320B1Span2p55_0_13))))
    (.leaf leaf_adv320B1Span2p55_0_14)

private theorem support_adv320B1Span2p55_0 : ∀ j, ((model_adv320B1Span2p55_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p55_0_0_valid : leaf_adv320B1Span2p55_0_0.Valid model_adv320B1Span2p55_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span2p55_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_1_valid : leaf_adv320B1Span2p55_0_1.Valid model_adv320B1Span2p55_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p55_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_2_valid : leaf_adv320B1Span2p55_0_2.Valid model_adv320B1Span2p55_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p55_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_3_valid : leaf_adv320B1Span2p55_0_3.Valid model_adv320B1Span2p55_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span2p55_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_4_valid : leaf_adv320B1Span2p55_0_4.Valid model_adv320B1Span2p55_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p55_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_5_valid : leaf_adv320B1Span2p55_0_5.Valid model_adv320B1Span2p55_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p55_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_6_valid : leaf_adv320B1Span2p55_0_6.Valid model_adv320B1Span2p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p55_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_7_valid : leaf_adv320B1Span2p55_0_7.Valid model_adv320B1Span2p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p55_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_8_valid : leaf_adv320B1Span2p55_0_8.Valid model_adv320B1Span2p55_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p55_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_9_valid : leaf_adv320B1Span2p55_0_9.Valid model_adv320B1Span2p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span2p55_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_10_valid : leaf_adv320B1Span2p55_0_10.Valid model_adv320B1Span2p55_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span2p55_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_11_valid : leaf_adv320B1Span2p55_0_11.Valid model_adv320B1Span2p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span2p55_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_12_valid : leaf_adv320B1Span2p55_0_12.Valid model_adv320B1Span2p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span2p55_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_13_valid : leaf_adv320B1Span2p55_0_13.Valid model_adv320B1Span2p55_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_adv320B1Span2p55_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p55_0_14_valid : leaf_adv320B1Span2p55_0_14.Valid model_adv320B1Span2p55_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p55_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span2p55_0_14 (by decide +kernel)

private theorem valid_adv320B1Span2p55_0 : tree_adv320B1Span2p55_0.Valid model_adv320B1Span2p55_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p55_0_0_valid,leaf_adv320B1Span2p55_0_1_valid⟩,leaf_adv320B1Span2p55_0_2_valid⟩,leaf_adv320B1Span2p55_0_3_valid⟩,leaf_adv320B1Span2p55_0_4_valid⟩,leaf_adv320B1Span2p55_0_5_valid⟩,leaf_adv320B1Span2p55_0_6_valid⟩,leaf_adv320B1Span2p55_0_7_valid⟩,leaf_adv320B1Span2p55_0_8_valid⟩,⟨⟨⟨leaf_adv320B1Span2p55_0_9_valid,leaf_adv320B1Span2p55_0_10_valid⟩,leaf_adv320B1Span2p55_0_11_valid⟩,⟨leaf_adv320B1Span2p55_0_12_valid,leaf_adv320B1Span2p55_0_13_valid⟩⟩⟩,leaf_adv320B1Span2p55_0_14_valid⟩

theorem middlePrimal_replay_adv320B1Span2p55_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p55_0.orders model_adv320B1Span2p55_0.signs := by
    simpa only [model_adv320B1Span2p55_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p55_0.orders model_adv320B1Span2p55_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p55_0.orders model_adv320B1Span2p55_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p55_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p55_0_0_valid
    · exact cap_adv320B1Span2p55_0_1_valid
    · exact cap_adv320B1Span2p55_0_2_valid
    · exact cap_adv320B1Span2p55_0_3_valid
    · exact cap_adv320B1Span2p55_0_4_valid
    · exact cap_adv320B1Span2p55_0_5_valid
    · exact cap_adv320B1Span2p55_0_6_valid
    · exact cap_adv320B1Span2p55_0_7_valid
    · exact cap_adv320B1Span2p55_0_8_valid
    · exact cap_adv320B1Span2p55_0_9_valid
    · exact cap_adv320B1Span2p55_0_10_valid
    · exact cap_adv320B1Span2p55_0_11_valid
    · exact cap_adv320B1Span2p55_0_12_valid
    · exact cap_adv320B1Span2p55_0_13_valid
  have hExtra : model_adv320B1Span2p55_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p55_0.extra.bound := by
    simp only [model_adv320B1Span2p55_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p55_0.signs i (model_adv320B1Span2p55_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p55_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p55_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p55_0 valid_adv320B1Span2p55_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p55_0 p ha hb X h

#print axioms solution
