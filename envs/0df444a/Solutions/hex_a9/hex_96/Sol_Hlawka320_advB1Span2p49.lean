-- Prove2me | solution 1 for Hlawka320.advB1Span2p49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:03:43.173971+00:00
-- url     : https://prove2.me/submissions/c4aac76d-7251-4026-a1d0-1b97e2c9cf15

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
private def cap_adv320B1Span2p49_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_0_valid : cap_adv320B1Span2p49_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_1_valid : cap_adv320B1Span2p49_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_2_valid : cap_adv320B1Span2p49_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_3_valid : cap_adv320B1Span2p49_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_4_valid : cap_adv320B1Span2p49_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_5_valid : cap_adv320B1Span2p49_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_6_valid : cap_adv320B1Span2p49_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_7_valid : cap_adv320B1Span2p49_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_8_valid : cap_adv320B1Span2p49_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_9 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_9_valid : cap_adv320B1Span2p49_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_10_valid : cap_adv320B1Span2p49_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_11_valid : cap_adv320B1Span2p49_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_12_valid : cap_adv320B1Span2p49_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_13_valid : cap_adv320B1Span2p49_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_14_valid : cap_adv320B1Span2p49_0_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_14) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p49_0_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_0_15_valid : cap_adv320B1Span2p49_0_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_0_15) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p49_0 : ChartReplay 64 79 16 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 17391185510459360636893421385185422345997008908357506548926194048132345189840487335458307742615363816737100702809565646434264393182236703119618526168825650581602697227338523851926800564252447891028025263368841372333703860069622188743003632945859989265211936478975719699806828935360825158516363513770233692264974181157597270985962053637698891402203447429800726155003091603104230284144331783427630202457262468188597354012231799903392401959308614759118218451222395249616436684248532589003071585273654237230092226949610771153145662080843494869027026665954602264427019225050437023547009516710541174436527346566456867091914180680794839790825623544183525683756915532794102066829065895687315400860260751278015845886221015426772507105119729502767890143801473500526318751707910859724409972689718625446608208249418512494645595385999247070367593746969186405931792187682983012327691000431309792973042839751939435639363177870489536167674475188487444525570704856977304280777907396355162803628371250598359294570899895062930824651380732019005128435773815326148158814891516793369397957124085324235472485578340457540553164842608674661722841975759300482433836176151197614630539422200379099141143576471095732245635295892274706588112712695819483288924566229397925997151744661698440905397779149619648057376164116216456478201606770809448612291642379380230624915086492272196174418224900526458363404849379830715904986694056992933475033628039703878041196171627272433776646932560142155140507113982778037066948217165844999898797314415269638054293894941976942772620054786247209150311564246427111766787238721963537397358076331887742264613596330885973378237174445002239797229016086894814908704998552734031794154691390204085622298380018139359063297791090095556246363250600755072214120978790633919912729228192282123566980916039027692843364248213701179398277871233506019448197035933575662458642390093482940780917307042214253771477098364690488220604178848096934366138627198984511027803216473915009909759433911042451913593601072896103997930008373327230691732175678732699367316882715 j.val
  caps := ![cap_adv320B1Span2p49_0_0,cap_adv320B1Span2p49_0_1,cap_adv320B1Span2p49_0_2,cap_adv320B1Span2p49_0_3,cap_adv320B1Span2p49_0_4,cap_adv320B1Span2p49_0_5,cap_adv320B1Span2p49_0_6,cap_adv320B1Span2p49_0_7,cap_adv320B1Span2p49_0_8,cap_adv320B1Span2p49_0_9,cap_adv320B1Span2p49_0_10,cap_adv320B1Span2p49_0_11,cap_adv320B1Span2p49_0_12,cap_adv320B1Span2p49_0_13,cap_adv320B1Span2p49_0_14,cap_adv320B1Span2p49_0_15]
  extra := asRow 0 0

private def leaf_adv320B1Span2p49_0_0 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3547438950599047606253861844440542033577940984076622144973665321116984476819781390119855110637057750492073502250862842863507925198359628730264485168453213002717403027119156065811919963001840166639573249832948039377578237510840256725844022985879682 (-10214559314488971/2500000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_1 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3542615032860829931115465939215405004241279704815721870244877665920901208072773046464366426168361512893899552358287355112208046856184419132113546393883725538774220497376229004462327950056299839469854131952066483507712656519131968432066476685377666 (-2040133864888772781/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_2 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3510788521831900284043438415171814849165881445643696134977636141435845237877130025754388830100126562949056534052660271719571042470897905334554035930803514362095538692662703773849091535964507087740904340934289710933288104043985611082532023888314496 (-2021805489905384241/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_3 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3438530010397507531145543738100057350922358086956549005238542802335289707015786714582499079942416161047487961046747775816943277008082233706285014113990047023652104354017974392491340327787624810579800885653891550476967787845051034968273963937362050 (-247524127868944251/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_4 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3530220861033714763799012698032955856667611565164662032299840761470163854968625644041563677790959798881276191976099542824904562354309467421758274129747766245260960349156060703619907316158930600028578114810722000133743209756937386691355693884969088 (-203299629576406023/50000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_5 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3511181231416293065726488645413092293091884753237187690867870689856408228069088429820015846271951258184929970850700515584807691516091680334400542385255614291570303121527058122799314110768197249755227687332680950891975523144409522929287639266230402 (-252753956103130731/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_6 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3455222472887623878093383998287585204050264043346624137618317691124736983581604569890416460312369031976256081467479628121359293070260437202373075406250314519715531903618404191572852215288809103037318330135351729725382004856647151532533816743743618 (-1989805929381524571/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_7 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3535304284349255951249969877781306837231640990279008073009155054667071716726942520959805947276715151277035991364530905390705675194733371269577722684330525563826668466399211448816761602159007809792715245543208764087408906459761609187377006529691778 (-1017961851937238013/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_8 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3455257844620435429515699700184260749814678133645052976638933766512065747001838628464634207156667267825168256138253159431900654161056808740127469957087266316462491655529443177913765297315495705344508949011921772236845512789520800492295707745591426 (-1989826299057458247/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_9 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3368297793942768550047886049235604050168502924895756079400350376192920154198757708411110131531834595814110682252998014239099333557340982666348895378512058553743438322060664642942096807770697393189607407547223096732914248617080994538987766936211586 (-242468433199837559109/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_10 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3505734609689610385915336924094996951198858466273839443395013089943636931849892638545959262218925766349753797992605477410302386543859794652324530229017677156722705841247193196485250883075200962601582737739451702502301142339720794390821962386821388 (-63090470312059262151/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_11 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3480581739230739026811054753302067200947511501904257627917288902907780780968894296377431256495174529779057583956767499589165008711492925504344248096407490770743996704876461855516543519624881739205351088521516230371287800422330612547956956789411970 (-2004409924289450253/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_12 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3448349703527178514231414438305717063634198723971720860404822349975424021891556452326683759383617662545494884381697493666789762913207560757443330638707946584124205009708362743713020146391189448143874032273975056919589267228830867241220859988013186 (-248231002534823061/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_13 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3538268425140121882284894200444154077089950946231195347998348620538461810588823014223507224805791214949010806286882477566022349947829013328894692895767319708214243933093635707221405762303927506480593558770382040097971404044587160760939370967863426 (-509407675212280947/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_14 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3497789019319550193265327112931355032605707994475956100694992337075461906841833347231138489643031908249321917096153835242006570020697991003861048810142053151551931065335938807638050378835411305964628125630036738176844637709034776368609346325622914 (-402863855847287373/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_0_15 : ReplayLeaf 79 16 := (decodeReplayLeaf 16 3393254791477674658731681145442244354188156090580534321747026701234049059642037491925511930286129918529910219958306125452348421201413281004322344055393917164391579629224293553703154687950392596369329559614175985896601973170963823089205540025344130 (-195411981042924213/50000000000000000:ℚ) true)

private def tree_adv320B1Span2p49_0 : ChartTree 79 16 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 0 true
                        (.split 0 false
                          (.split 2 false
                            (.leaf leaf_adv320B1Span2p49_0_0)
                            (.leaf leaf_adv320B1Span2p49_0_1))
                          (.leaf leaf_adv320B1Span2p49_0_2))
                        (.leaf leaf_adv320B1Span2p49_0_3))
                      (.leaf leaf_adv320B1Span2p49_0_4))
                    (.leaf leaf_adv320B1Span2p49_0_5))
                  (.leaf leaf_adv320B1Span2p49_0_6))
                (.leaf leaf_adv320B1Span2p49_0_7))
              (.leaf leaf_adv320B1Span2p49_0_8))
            (.leaf leaf_adv320B1Span2p49_0_9))
          (.leaf leaf_adv320B1Span2p49_0_10))
        (.leaf leaf_adv320B1Span2p49_0_11))
      (.leaf leaf_adv320B1Span2p49_0_12))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span2p49_0_13)
        (.leaf leaf_adv320B1Span2p49_0_14))
      (.leaf leaf_adv320B1Span2p49_0_15))

private theorem support_adv320B1Span2p49_0 : ∀ j, ((model_adv320B1Span2p49_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p49_0_0_valid : leaf_adv320B1Span2p49_0_0.Valid model_adv320B1Span2p49_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B1Span2p49_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_1_valid : leaf_adv320B1Span2p49_0_1.Valid model_adv320B1Span2p49_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p49_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_2_valid : leaf_adv320B1Span2p49_0_2.Valid model_adv320B1Span2p49_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p49_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_3_valid : leaf_adv320B1Span2p49_0_3.Valid model_adv320B1Span2p49_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p49_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_4_valid : leaf_adv320B1Span2p49_0_4.Valid model_adv320B1Span2p49_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p49_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_5_valid : leaf_adv320B1Span2p49_0_5.Valid model_adv320B1Span2p49_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p49_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_6_valid : leaf_adv320B1Span2p49_0_6.Valid model_adv320B1Span2p49_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span2p49_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_7_valid : leaf_adv320B1Span2p49_0_7.Valid model_adv320B1Span2p49_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p49_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_8_valid : leaf_adv320B1Span2p49_0_8.Valid model_adv320B1Span2p49_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p49_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_9_valid : leaf_adv320B1Span2p49_0_9.Valid model_adv320B1Span2p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p49_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_10_valid : leaf_adv320B1Span2p49_0_10.Valid model_adv320B1Span2p49_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p49_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_11_valid : leaf_adv320B1Span2p49_0_11.Valid model_adv320B1Span2p49_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p49_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_12_valid : leaf_adv320B1Span2p49_0_12.Valid model_adv320B1Span2p49_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span2p49_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_13_valid : leaf_adv320B1Span2p49_0_13.Valid model_adv320B1Span2p49_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span2p49_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_14_valid : leaf_adv320B1Span2p49_0_14.Valid model_adv320B1Span2p49_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span2p49_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_0_15_valid : leaf_adv320B1Span2p49_0_15.Valid model_adv320B1Span2p49_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span2p49_0_15 (by decide +kernel)

private theorem valid_adv320B1Span2p49_0 : tree_adv320B1Span2p49_0.Valid model_adv320B1Span2p49_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p49_0_0_valid,leaf_adv320B1Span2p49_0_1_valid⟩,leaf_adv320B1Span2p49_0_2_valid⟩,leaf_adv320B1Span2p49_0_3_valid⟩,leaf_adv320B1Span2p49_0_4_valid⟩,leaf_adv320B1Span2p49_0_5_valid⟩,leaf_adv320B1Span2p49_0_6_valid⟩,leaf_adv320B1Span2p49_0_7_valid⟩,leaf_adv320B1Span2p49_0_8_valid⟩,leaf_adv320B1Span2p49_0_9_valid⟩,leaf_adv320B1Span2p49_0_10_valid⟩,leaf_adv320B1Span2p49_0_11_valid⟩,leaf_adv320B1Span2p49_0_12_valid⟩,⟨⟨leaf_adv320B1Span2p49_0_13_valid,leaf_adv320B1Span2p49_0_14_valid⟩,leaf_adv320B1Span2p49_0_15_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span2p49_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p49_0.orders model_adv320B1Span2p49_0.signs := by
    simpa only [model_adv320B1Span2p49_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p49_0.orders model_adv320B1Span2p49_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p49_0.orders model_adv320B1Span2p49_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p49_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p49_0_0_valid
    · exact cap_adv320B1Span2p49_0_1_valid
    · exact cap_adv320B1Span2p49_0_2_valid
    · exact cap_adv320B1Span2p49_0_3_valid
    · exact cap_adv320B1Span2p49_0_4_valid
    · exact cap_adv320B1Span2p49_0_5_valid
    · exact cap_adv320B1Span2p49_0_6_valid
    · exact cap_adv320B1Span2p49_0_7_valid
    · exact cap_adv320B1Span2p49_0_8_valid
    · exact cap_adv320B1Span2p49_0_9_valid
    · exact cap_adv320B1Span2p49_0_10_valid
    · exact cap_adv320B1Span2p49_0_11_valid
    · exact cap_adv320B1Span2p49_0_12_valid
    · exact cap_adv320B1Span2p49_0_13_valid
    · exact cap_adv320B1Span2p49_0_14_valid
    · exact cap_adv320B1Span2p49_0_15_valid
  have hExtra : model_adv320B1Span2p49_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p49_0.extra.bound := by
    simp only [model_adv320B1Span2p49_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p49_0.signs i (model_adv320B1Span2p49_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p49_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p49_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p49_0 valid_adv320B1Span2p49_0
private def cap_adv320B1Span2p49_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p49_1_6_valid : cap_adv320B1Span2p49_1_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p49_1_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p49_1 : ChartReplay 64 48 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 297253419461123139760217724683786274819203900481013864577239869766747658012259764512453087904057265367360065716384319318922011867236449555841465623388993737263042019050207419798872812423408317965372381746260231557368637250015167371864508666420827345823079918776172956830256211014516627589506893583188735456729617711810506339865186332436850725904378632013876959530023218844590263493747057937898110725015597401281301759834437463857570818901849943577442497172018029826292949201432431085425901770128622955178711444529559638712167872141230530742701162902059011867438730540277948672449147550649783261099875806878431089323173940626856335529235086636259447622533464075567469105425659078399698147580964317653690944201950122132601794501589867883901094745398552877588006656633677336839644010818590343402185464187871506988074649999509775209704991796338530868084624342716581310102060621400941779632317309639368524606652884350422644681678207671690941079065498387130741080000699573701922901700728221363991287717289151410424621437673295974921307021176296898851835207574109832156570838158404186861692530957865484438989095931063898493099615297885624425255077714419261920072948871151453454089981973173717070330130154625826893893400020216535049620512356584202499 j.val
  caps := ![cap_adv320B1Span2p49_0_0,cap_adv320B1Span2p49_0_6,cap_adv320B1Span2p49_0_3,cap_adv320B1Span2p49_0_4,cap_adv320B1Span2p49_0_5,cap_adv320B1Span2p49_0_10,cap_adv320B1Span2p49_1_6,cap_adv320B1Span2p49_0_11,cap_adv320B1Span2p49_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span2p49_1_0 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3545516634969456026140000829263469692236600233048972707889094327613669558132395266891024667265947882090907868987567278280022555688253881933258488438335588370226241770705529004604674042108563807424877303213966791821938071461685319906096655929528450 (-510451207725192927/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_1 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3512033487010995225081469712056659698050535442154072460955387662529320328012292456127125866822644595019843540044599224846368399648918607911025608193997403440565946582256953284730117763597289694435627675314049778890490344828131100883887432990695554 (-505630620108037088463/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_2 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3524875874433271337683987679421692867371971571739566810172152017483374475446210714244635704708140466716581850410842186903893123297736801590176995632231930287050081245110267373366137305704824489638762168655882130799586393984962324437217117649485952 (-2029918181092266279/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_3 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3430833819395395359766656403497110391077935745004351654927876310990996230889371354722281307747243987121441021689659734089245296526529588909376997705578197180696728395979587714190099187815697733724972661947228296563196173076763291445863792907743362 (-1975760892060508779/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_4 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3426437722505067766370521270012468555487462029526378383865033753872257337417061762155286970944083447953185647234571253520682612477124505348781319706146884440700982042157066030823211762062843693434364969956950350013586948306493416184612378852827266 (-493307312889773283/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_5 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3419322117603381013401241788276707141080232457113304915022899748184370589234607528102918886950860565373699221035989490451554587103752557806708486318966205386530526473865190459739045414205911762002985744910594919640787286932199478142781823634989186 (-1969131510754692003/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_6 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3429477034739892674829752481948375625045879997982431160674863534039906026744359264665549049072350244885999655462862497017094846156219996473850470852119780694274467659072169970047671189286788500928945643792121843748067050306640028149291837667872898 (-1974979584372643947/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_7 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3457114027091257147288062118327405597273877746018248079589195239402082409734256461265652782973984097997593233647800563081483158012218075246037106432090450132813465313917564374851464764303889474232665034229767092202011719019374614366470685002301568 (-49772380694495177649/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_8 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3487399783988358678774686728095914850840393153630767165451931463868835722071482289002873729562627793523677560366854735811720332339045569325247571022701370831328986519909294110423869404479099617011666828186235416041369142065212739826683978859372674 (-125521018907059023/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_9 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3362956453912717761393468928226149079972147166920237440126595365058798877066088554771967268828263106955476449832875266664834943148860519461171281928979274412337019680596407879683945144105959166943779294803554945961632461168047821896039451397890178 (-484167853908350061/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_10 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3394524240772266094693453856712951922924820931161252801171418774322557003665071695106598558487199798692638099840353518657105876673709173392598448091817632673220833502959467599353971131883207977192980837367849295241596693571005984572905038721327234 (-195485080833799917/50000000000000000:ℚ) true)
private def leaf_adv320B1Span2p49_1_11 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3376279537453582773418594408443653997005761422683391212189136332755223242884018666359546681431121292126178167603877792230798770064479475383855351300177204202767223061046537887016172685817029129200499603619380950472990803675828076773035312076017794 (-1944343985856398727/500000000000000000:ℚ) true)

private def tree_adv320B1Span2p49_1 : ChartTree 48 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.split 0 true
                (.split 2 true
                  (.split 1 true
                    (.split 0 false
                      (.split 1 false
                        (.leaf leaf_adv320B1Span2p49_1_0)
                        (.leaf leaf_adv320B1Span2p49_1_1))
                      (.leaf leaf_adv320B1Span2p49_1_2))
                    (.leaf leaf_adv320B1Span2p49_1_3))
                  (.leaf leaf_adv320B1Span2p49_1_4))
                (.leaf leaf_adv320B1Span2p49_1_5))
              (.leaf leaf_adv320B1Span2p49_1_6))
            (.leaf leaf_adv320B1Span2p49_1_7))
          (.leaf leaf_adv320B1Span2p49_1_8))
        (.leaf leaf_adv320B1Span2p49_1_9))
      (.leaf leaf_adv320B1Span2p49_1_10))
    (.leaf leaf_adv320B1Span2p49_1_11)

private theorem support_adv320B1Span2p49_1 : ∀ j, ((model_adv320B1Span2p49_1.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p49_1_0_valid : leaf_adv320B1Span2p49_1_0.Valid model_adv320B1Span2p49_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span2p49_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_1_valid : leaf_adv320B1Span2p49_1_1.Valid model_adv320B1Span2p49_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span2p49_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_2_valid : leaf_adv320B1Span2p49_1_2.Valid model_adv320B1Span2p49_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span2p49_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_3_valid : leaf_adv320B1Span2p49_1_3.Valid model_adv320B1Span2p49_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p49_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_4_valid : leaf_adv320B1Span2p49_1_4.Valid model_adv320B1Span2p49_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span2p49_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_5_valid : leaf_adv320B1Span2p49_1_5.Valid model_adv320B1Span2p49_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span2p49_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_6_valid : leaf_adv320B1Span2p49_1_6.Valid model_adv320B1Span2p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p49_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_7_valid : leaf_adv320B1Span2p49_1_7.Valid model_adv320B1Span2p49_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span2p49_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_8_valid : leaf_adv320B1Span2p49_1_8.Valid model_adv320B1Span2p49_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p49_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_9_valid : leaf_adv320B1Span2p49_1_9.Valid model_adv320B1Span2p49_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span2p49_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_10_valid : leaf_adv320B1Span2p49_1_10.Valid model_adv320B1Span2p49_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p49_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p49_1_11_valid : leaf_adv320B1Span2p49_1_11.Valid model_adv320B1Span2p49_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p49_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span2p49_1_11 (by decide +kernel)

private theorem valid_adv320B1Span2p49_1 : tree_adv320B1Span2p49_1.Valid model_adv320B1Span2p49_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p49_1_0_valid,leaf_adv320B1Span2p49_1_1_valid⟩,leaf_adv320B1Span2p49_1_2_valid⟩,leaf_adv320B1Span2p49_1_3_valid⟩,leaf_adv320B1Span2p49_1_4_valid⟩,leaf_adv320B1Span2p49_1_5_valid⟩,leaf_adv320B1Span2p49_1_6_valid⟩,leaf_adv320B1Span2p49_1_7_valid⟩,leaf_adv320B1Span2p49_1_8_valid⟩,leaf_adv320B1Span2p49_1_9_valid⟩,leaf_adv320B1Span2p49_1_10_valid⟩,leaf_adv320B1Span2p49_1_11_valid⟩

theorem middlePrimal_replay_adv320B1Span2p49_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p49_1.orders model_adv320B1Span2p49_1.signs := by
    simpa only [model_adv320B1Span2p49_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p49_1.orders model_adv320B1Span2p49_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p49_1.orders model_adv320B1Span2p49_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p49_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p49_0_0_valid
    · exact cap_adv320B1Span2p49_0_6_valid
    · exact cap_adv320B1Span2p49_0_3_valid
    · exact cap_adv320B1Span2p49_0_4_valid
    · exact cap_adv320B1Span2p49_0_5_valid
    · exact cap_adv320B1Span2p49_0_10_valid
    · exact cap_adv320B1Span2p49_1_6_valid
    · exact cap_adv320B1Span2p49_0_11_valid
    · exact cap_adv320B1Span2p49_0_12_valid
  have hExtra : model_adv320B1Span2p49_1.extra.eval (chartPoint p X)≤model_adv320B1Span2p49_1.extra.bound := by
    simp only [model_adv320B1Span2p49_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p49_1.signs i (model_adv320B1Span2p49_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p49_1 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p49_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p49_1 valid_adv320B1Span2p49_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p49_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span2p49_1 p ha hb X h

#print axioms solution
