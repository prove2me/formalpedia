-- Prove2me | solution 1 for Hlawka320.advB1Span2p45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:50:52.174347+00:00
-- url     : https://prove2.me/submissions/f9f3ba6b-56fc-47df-818d-2f057ae03fc6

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
private def cap_adv320B1Span2p45_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_0_valid : cap_adv320B1Span2p45_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_1_valid : cap_adv320B1Span2p45_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_2_valid : cap_adv320B1Span2p45_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_3_valid : cap_adv320B1Span2p45_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_4_valid : cap_adv320B1Span2p45_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_5_valid : cap_adv320B1Span2p45_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_6_valid : cap_adv320B1Span2p45_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_7_valid : cap_adv320B1Span2p45_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_8_valid : cap_adv320B1Span2p45_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_9_valid : cap_adv320B1Span2p45_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_10_valid : cap_adv320B1Span2p45_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_11_valid : cap_adv320B1Span2p45_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p45_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p45_0_12_valid : cap_adv320B1Span2p45_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p45_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p45_0 : ChartReplay 64 67 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 664958946005968548072570727626621110990871249224145357819135195169175405683872518315078382436480710177933441060055807520600228974069887864204063696131327208839903082162791721680314799542814753903950819338322955223804721132430316077721353085281312163192776453255054709991297158740351638740377831329149556319463752711315303851479319421151257557115117315425065707041479686051056896423830433297562264549092188705407239668467777730158777773078153481316725632477230939262335675287698408632395943588881136832239375008460157471314026663887177569443090124031767255802160408911914663991805265586675262075293348692828760888175210165968278634611430391822223862381626208529630207071519640399649012995776984597775938618905536740775353417331457490434880088687405281531544549724784881919175694730597379651607686087656122159155607316319797830629317627292094071174284647473415875965344630269918641248411987381866620915399854819535254893770911386433704260379046109659372181255292950652999975809697457330743121296559529733122138024571557427657310178512874917429567218202470815234364311116765834598955922570582669958625044426328887025159317021003655011105059665661607964521398597000209098237860873601933251159084928873897182341982848689291482737466135259951560461952494283795628324965855027084338235895524320835158299256542514219623982111636136834693961389897471942123643036284667348825259653164154295132655521899339901557635103078240390701389264320537627614886909304205669225999985956431379027230046092142314600670179263167019591257646260748941238006329686336342066322964089992474470039314556397402612074180470743951308385327108211637269930866605385305382350111107154014446118432205252534743256795451054304990969591952032345188769045612102521885481690378 j.val
  caps := ![cap_adv320B1Span2p45_0_0,cap_adv320B1Span2p45_0_1,cap_adv320B1Span2p45_0_2,cap_adv320B1Span2p45_0_3,cap_adv320B1Span2p45_0_4,cap_adv320B1Span2p45_0_5,cap_adv320B1Span2p45_0_6,cap_adv320B1Span2p45_0_7,cap_adv320B1Span2p45_0_8,cap_adv320B1Span2p45_0_9,cap_adv320B1Span2p45_0_10,cap_adv320B1Span2p45_0_11,cap_adv320B1Span2p45_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span2p45_0_0 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3547306736375371014095665249801656443606246260952603303401267143908893891605858254020507786138238006575008726799026182910392648411535666504082473133212835803851358772446439032691385290337076803654118114813862666096902885605239123745779510017229056 (-408567142786873791/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_1 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3525507512519197963770954016739258821418347795557092959470309166383012106472097133264970150864123104910178582178379629956994336908624155132645266358177060113526885880423368222512886983817471331595839312842272641550260211730556537532259910985941248 (-2030281922231016849/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_2 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3466494777333338322827949647056693857124867050193674218441033767085667551180185930726964365796373626955237080140900816704425555568169047377890164942801647037256740044862207144810852192082375158078303122163258719032763477915586797994508022817267840 (-124768591436110977/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_3 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3506946729688237827293694069878390701098295972642596286640148017119681077924370930494158645448461797418241307047967152767885780453705551780707931788663096230773229035329394889038042102835253159407687732293164868899982989688649646827181952288915713 (-2019593061273063453/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_4 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3268179588893724809793441841437916006285720741008454205160281143499601195325570410855044362231157935269702882078549115082679720502743808862433596004580047164160890406399117934015798080854433932673078691619359756557791713036015975111068305927106690 (-470522754518654133/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_5 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3445245977231054946952473216423226495826904416341944517856490607532004807371023782717013737728166218532708953874007656737245444262826738675847819553255807636184272516879978228427232729859684588664579159938767930502278408872396142139827753075310856 (-396812122525594227/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_6 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3397659848512395877620529043785965692811645497365799388365738815178030298833352784342628449426051177837659208893064586812321894200147132436284844719660986118849672898151218520074922255917666769096983070737062425643257537534607146688948868409573640 (-19566565473439197873/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_7 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3542163847915492748553693510061949032200507486865162287027060710616988410611361038785635317425687647257789876606611034240691371930495099033870205217947636378344596979563141585899230834902259354775102547340196821115508820013738117994827246119125256 (-2039874008581927497/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_8 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3541142365407624260606705011226105494597147932234928689013948576016496244760405778633654117985255537958730964363703505311514823302534153953093536241460901917616517994353599055138007810200094308710000683497909151206453196106872036006649034033389696 (-2039285801477980227/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p45_0_9 : ReplayLeaf 67 13 := (decodeReplayLeaf 16 3544904427894337350567554127245200722255835943245175128164426397901040555785161534779799543928572751340909323580637649630276873165767229624936159517111039761211002448789309477915375771629624651043013645401631741033862704559269473769826348676604038 (-408290458476371307/100000000000000000:ℚ) true)

private def tree_adv320B1Span2p45_0 : ChartTree 67 13 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B1Span2p45_0_0)
                    (.leaf leaf_adv320B1Span2p45_0_1))
                  (.leaf leaf_adv320B1Span2p45_0_2))
                (.leaf leaf_adv320B1Span2p45_0_3))
              (.leaf leaf_adv320B1Span2p45_0_4))
            (.leaf leaf_adv320B1Span2p45_0_5))
          (.leaf leaf_adv320B1Span2p45_0_6))
        (.leaf leaf_adv320B1Span2p45_0_7))
      (.leaf leaf_adv320B1Span2p45_0_8))
    (.leaf leaf_adv320B1Span2p45_0_9)

private theorem support_adv320B1Span2p45_0 : ∀ j, ((model_adv320B1Span2p45_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p45_0_0_valid : leaf_adv320B1Span2p45_0_0.Valid model_adv320B1Span2p45_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B1Span2p45_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_1_valid : leaf_adv320B1Span2p45_0_1.Valid model_adv320B1Span2p45_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p45_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_2_valid : leaf_adv320B1Span2p45_0_2.Valid model_adv320B1Span2p45_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span2p45_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_3_valid : leaf_adv320B1Span2p45_0_3.Valid model_adv320B1Span2p45_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span2p45_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_4_valid : leaf_adv320B1Span2p45_0_4.Valid model_adv320B1Span2p45_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p45_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_5_valid : leaf_adv320B1Span2p45_0_5.Valid model_adv320B1Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span2p45_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_6_valid : leaf_adv320B1Span2p45_0_6.Valid model_adv320B1Span2p45_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span2p45_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_7_valid : leaf_adv320B1Span2p45_0_7.Valid model_adv320B1Span2p45_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p45_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_8_valid : leaf_adv320B1Span2p45_0_8.Valid model_adv320B1Span2p45_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span2p45_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p45_0_9_valid : leaf_adv320B1Span2p45_0_9.Valid model_adv320B1Span2p45_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p45_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span2p45_0_9 (by decide +kernel)

private theorem valid_adv320B1Span2p45_0 : tree_adv320B1Span2p45_0.Valid model_adv320B1Span2p45_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p45_0_0_valid,leaf_adv320B1Span2p45_0_1_valid⟩,leaf_adv320B1Span2p45_0_2_valid⟩,leaf_adv320B1Span2p45_0_3_valid⟩,leaf_adv320B1Span2p45_0_4_valid⟩,leaf_adv320B1Span2p45_0_5_valid⟩,leaf_adv320B1Span2p45_0_6_valid⟩,leaf_adv320B1Span2p45_0_7_valid⟩,leaf_adv320B1Span2p45_0_8_valid⟩,leaf_adv320B1Span2p45_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span2p45_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p45_0.orders model_adv320B1Span2p45_0.signs := by
    simpa only [model_adv320B1Span2p45_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p45_0.orders model_adv320B1Span2p45_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p45_0.orders model_adv320B1Span2p45_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p45_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p45_0_0_valid
    · exact cap_adv320B1Span2p45_0_1_valid
    · exact cap_adv320B1Span2p45_0_2_valid
    · exact cap_adv320B1Span2p45_0_3_valid
    · exact cap_adv320B1Span2p45_0_4_valid
    · exact cap_adv320B1Span2p45_0_5_valid
    · exact cap_adv320B1Span2p45_0_6_valid
    · exact cap_adv320B1Span2p45_0_7_valid
    · exact cap_adv320B1Span2p45_0_8_valid
    · exact cap_adv320B1Span2p45_0_9_valid
    · exact cap_adv320B1Span2p45_0_10_valid
    · exact cap_adv320B1Span2p45_0_11_valid
    · exact cap_adv320B1Span2p45_0_12_valid
  have hExtra : model_adv320B1Span2p45_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p45_0.extra.bound := by
    simp only [model_adv320B1Span2p45_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p45_0.signs i (model_adv320B1Span2p45_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p45_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p45_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p45_0 valid_adv320B1Span2p45_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p45_0 p ha hb X h

#print axioms solution
