-- Prove2me | solution 1 for Hlawka320.advB1Span2p37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:23:47.333864+00:00
-- url     : https://prove2.me/submissions/ec7fcc4c-d989-4144-afc3-ec01d3cf5755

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
private def cap_adv320B1Span2p37_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_0_valid : cap_adv320B1Span2p37_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_1_valid : cap_adv320B1Span2p37_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_2_valid : cap_adv320B1Span2p37_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_3_valid : cap_adv320B1Span2p37_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_4_valid : cap_adv320B1Span2p37_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_5_valid : cap_adv320B1Span2p37_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_6_valid : cap_adv320B1Span2p37_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_7_valid : cap_adv320B1Span2p37_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_8_valid : cap_adv320B1Span2p37_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_9_valid : cap_adv320B1Span2p37_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_10_valid : cap_adv320B1Span2p37_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_11_valid : cap_adv320B1Span2p37_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p37_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p37_0_12_valid : cap_adv320B1Span2p37_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p37_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p37_0 : ChartReplay 64 93 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 19320206617635858516933110717705533860168734325712371927190897454139560596859386903526486880244346256022175551592280939353968908134903939491839657387507039058566620930947804749893469268410114944801435317619293266408649632894147145173834715015715212318509019860738071558426225911509455290598276312800450020761411523327471515596486881022047719797224850837276828117756791715001952930055507581396502141453692748446061286217686613141063501879088784381305988455457527377561025999987123819328816217672163397863599108710609355464899293238415431883798386710298099617536687039679803381731243863154863412117920944409853951157359136772660437479424837094800990492450538892012300298480406501621849212446023517515738117387272488962072777100344849180875369802174702439636331802009623578941857661514217755515629541731723276198684759051153003785081600765098895123180979796476934939006068880746504655628982646924777165288188593818011547289829092557981916055566904418699820155872121698454271152965070574484235824406640857495500888094910489153378702085042958361792093301580841756434143464466353958141372433770538108996240359595288758716278201911781138491751884563312843842855482962329168652271229433095376827072034573829931193218901551722066193821050066287230170864906539932748994609238728865717775595196815126252977375822957271416162054533330400134514624494280208094266832080822395179142647638767604690373198883070656381387670414418300783932984374187465804601382734209897786692032446668219024859546456114152789481156442954874889075237781574268023061915426320352334527028498797761167536413267158800894680024349684753175817838639437199080051338797471459082869565380137941528809178150352653570779775469427265975861314959512432719939919838009744093737115419050900562783222875781767981389537261610180543613968566781362680184978883851069934113228965934318099452917547274045094623115967410990520831883023187441136899090321503350938850235559445504598585474243003253393360624037209168880809192789586495108533433431503946936364411116682850530867674527892307801760638060804104138330396937787976605843604546707737764051766032116408783205968012590896405022699916346832386383662899608656130613030063368907060655017901341613586180856526386654513983628113459176788363836966678990530241170623640293086472618855929093625850697201659415004269094153552912407564201797162752086007238882611293027558990295932356194281300105975403797611448572161588520 j.val
  caps := ![cap_adv320B1Span2p37_0_0,cap_adv320B1Span2p37_0_1,cap_adv320B1Span2p37_0_2,cap_adv320B1Span2p37_0_3,cap_adv320B1Span2p37_0_4,cap_adv320B1Span2p37_0_5,cap_adv320B1Span2p37_0_6,cap_adv320B1Span2p37_0_7,cap_adv320B1Span2p37_0_8,cap_adv320B1Span2p37_0_9,cap_adv320B1Span2p37_0_10,cap_adv320B1Span2p37_0_11,cap_adv320B1Span2p37_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span2p37_0_0 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3547471769732584515666998833118896988571488142934820661691160989236906676815198375990573114707713910501328793633522542680563905873321845955251798412112267723858539032054906632403746750277875275849670391647409373183677275454993621640005742812692736 (-20429307439510821/5000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_1 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3445009861798109386258556492505619119615902852661121181034503445034357396634038457154806432951634092182451376371104093985391580928071892033463551663619518793235808449164323034477266412254386970843150553880179970578055341140556391397564505634406530 (-99196232750778699/25000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_2 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3471289652743069592406663674760667295098408569720292879301700974480152879234138430292224039515495812804932157002546310026253141750683981087404883326648822099973461541965308628238889258761825551955021462838345070851698194590546135694136686805729410 (-1999058716281208329/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_3 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3535442307038629842217426807382543892629058467189290453746329120346535487867736362105476878335347509534204870145719157297480196634929677988306499075803786794746365948277106159319781824161588339225481403791303022326783091992076416064968176848568576 (-101800160132335869/25000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_4 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3535947357038057889810786277871650469010932400162433157689222909463616861997279342376861473105107540905844070381202245576120596398203836211455744684760655532099689907023824423324089889907710306496091755714661579749871033251382472008352702120423552 (-509073515105087583/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_5 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3528420705512287763662766926891732339095009187557391630435951994326830042418656481585666620758388995319830897332780944040967380338487815014727195562806050633230134666828024292715233839405397010861667919373249757276708822426760787308065876284244227 (-2031959565845775513/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_6 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3439849079096374076671760593418822992774331462526861252289630294222833529922723224201836156497723723105507547005577894628893665597361051414118943665469001977260369119914804006293238951491626204464803804417076463962196348898979817438452449020182789 (-1980952661956772703/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_7 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3522497841692282437328147731076097529777795484401632359642344568337360803761582364252496174981510766300706720523234586610570342978887227678423836274409172367264378955688300797012584637086022866191549032571948385941055571610398368635297843673800834 (-8114194783648101/2000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_8 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3332683277683473044494890030634508884665419430905837201590814522883456909255893706087969477326504641853403670749001022580882331286406008266382701099169641715812786063505344471772352179520902398066316780942467785832633318808405027913820772984803458 (-119952350475671859/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_9 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3430921545460277668786545534862832038626266613065053398390179471643441400666556840070928968487204261425046459633802859099176594807658378515121478108519761850768787285727113287114722501009487348338215851969665397465589439401972562878820155575238786 (-1975811389215278247/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_10 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3544245518671257448504597333645102962888135307501143325997436852980941391571700470603683304957649245223133963102932933167906795570799004956961382348733590359467144736227561364056330708053423499183209988197988282188238575951848784050522675224440962 (-255134100440212203/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_11 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3534275638935258316317510350986953633393225510782532794532562448742002623530750702982380057446695566876538663380792820231537432504804348468534896899876827224032638371294836537993581308507269568288284140698998343616185892818741044894945863320961284 (-254416418721308211/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_12 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3466878578867199762608331333861990678803143900147095253362688101436869533587141853220897838108110249527931083982606313660583465830371633805084157371289842978126200783388804478484655973308064393350441222173559173127171085659601003704956419022487817 (-81680892635702311179/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_13 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 2970221994700557877394447561743153751295449893500746596020166757851386459646502003208866538878393437487084975353412480771856986504643660358075439565930727134554825929675949712861485305516280342951136243283195689976471837496154301217466463619612802 (-397058773611243357/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_14 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 2941119940599950269902012489550156227534575840532589185213188127149248338084212028366799448313126200893684742408787027532820674439577232374195166608418864620459827598031040422999181294546854011551023460220766726824450083554067901704770095332884610 (-201911509980253227/50000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_15 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3497958923452931850587916732016494928996389532462993286356234019702235755402718929369353547556044998990151669842693018326454494118082345829350560631030810361875434005987892204491742012646141261754788448569204093504701287185288411425909332799930634 (-251802148132353351051/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_16 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3503294168501039078526041798274806954877999265379704315813292256950028887026016433563388120119629282875457501566845932565741559579373875686530503791204823341056732276837982071658542085731721994888508194203650105764946841738773712784841040292872322 (-2017489611590500053/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_17 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3504519728716257301054153124910883987554178952237342479063488818887804327829563476479978968058312107470453110672033059194092321685791712653599031767159739295842610750221773351162153088222288026270710177951492962534368177612019293995278788512563330 (-40363907888798517/10000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_0_18 : ReplayLeaf 93 13 := (decodeReplayLeaf 16 3421436607492682503758112169350977725603326092208957721506289371317873978681983553494405457911387999366168037677530754610439954764631033109322915129195256560054448686289457865211956277497410866569329936292648102221508011949284554169606027750899979 (-394069845871712487/100000000000000000:ℚ) true)

private def tree_adv320B1Span2p37_0 : ChartTree 93 13 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.split 2 false
                        (.split 2 true
                          (.leaf leaf_adv320B1Span2p37_0_0)
                          (.leaf leaf_adv320B1Span2p37_0_1))
                        (.leaf leaf_adv320B1Span2p37_0_2))
                      (.leaf leaf_adv320B1Span2p37_0_3))
                    (.split 1 false
                      (.leaf leaf_adv320B1Span2p37_0_4)
                      (.leaf leaf_adv320B1Span2p37_0_5)))
                  (.leaf leaf_adv320B1Span2p37_0_6))
                (.leaf leaf_adv320B1Span2p37_0_7))
              (.leaf leaf_adv320B1Span2p37_0_8))
            (.leaf leaf_adv320B1Span2p37_0_9))
          (.leaf leaf_adv320B1Span2p37_0_10))
        (.split 0 false
          (.leaf leaf_adv320B1Span2p37_0_11)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span2p37_0_12)
              (.leaf leaf_adv320B1Span2p37_0_13))
            (.leaf leaf_adv320B1Span2p37_0_14))))
      (.leaf leaf_adv320B1Span2p37_0_15))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span2p37_0_16)
        (.leaf leaf_adv320B1Span2p37_0_17))
      (.leaf leaf_adv320B1Span2p37_0_18))

private theorem support_adv320B1Span2p37_0 : ∀ j, ((model_adv320B1Span2p37_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p37_0_0_valid : leaf_adv320B1Span2p37_0_0.Valid model_adv320B1Span2p37_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span2p37_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_1_valid : leaf_adv320B1Span2p37_0_1.Valid model_adv320B1Span2p37_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p37_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_2_valid : leaf_adv320B1Span2p37_0_2.Valid model_adv320B1Span2p37_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span2p37_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_3_valid : leaf_adv320B1Span2p37_0_3.Valid model_adv320B1Span2p37_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span2p37_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_4_valid : leaf_adv320B1Span2p37_0_4.Valid model_adv320B1Span2p37_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span2p37_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_5_valid : leaf_adv320B1Span2p37_0_5.Valid model_adv320B1Span2p37_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span2p37_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_6_valid : leaf_adv320B1Span2p37_0_6.Valid model_adv320B1Span2p37_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span2p37_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_7_valid : leaf_adv320B1Span2p37_0_7.Valid model_adv320B1Span2p37_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span2p37_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_8_valid : leaf_adv320B1Span2p37_0_8.Valid model_adv320B1Span2p37_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p37_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_9_valid : leaf_adv320B1Span2p37_0_9.Valid model_adv320B1Span2p37_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p37_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_10_valid : leaf_adv320B1Span2p37_0_10.Valid model_adv320B1Span2p37_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span2p37_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_11_valid : leaf_adv320B1Span2p37_0_11.Valid model_adv320B1Span2p37_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span2p37_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_12_valid : leaf_adv320B1Span2p37_0_12.Valid model_adv320B1Span2p37_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span2p37_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_13_valid : leaf_adv320B1Span2p37_0_13.Valid model_adv320B1Span2p37_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p37_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_14_valid : leaf_adv320B1Span2p37_0_14.Valid model_adv320B1Span2p37_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span2p37_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_15_valid : leaf_adv320B1Span2p37_0_15.Valid model_adv320B1Span2p37_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span2p37_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_16_valid : leaf_adv320B1Span2p37_0_16.Valid model_adv320B1Span2p37_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span2p37_0_16 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_17_valid : leaf_adv320B1Span2p37_0_17.Valid model_adv320B1Span2p37_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span2p37_0_17 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_0_18_valid : leaf_adv320B1Span2p37_0_18.Valid model_adv320B1Span2p37_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span2p37_0_18 (by decide +kernel)

private theorem valid_adv320B1Span2p37_0 : tree_adv320B1Span2p37_0.Valid model_adv320B1Span2p37_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p37_0_0_valid,leaf_adv320B1Span2p37_0_1_valid⟩,leaf_adv320B1Span2p37_0_2_valid⟩,leaf_adv320B1Span2p37_0_3_valid⟩,⟨leaf_adv320B1Span2p37_0_4_valid,leaf_adv320B1Span2p37_0_5_valid⟩⟩,leaf_adv320B1Span2p37_0_6_valid⟩,leaf_adv320B1Span2p37_0_7_valid⟩,leaf_adv320B1Span2p37_0_8_valid⟩,leaf_adv320B1Span2p37_0_9_valid⟩,leaf_adv320B1Span2p37_0_10_valid⟩,⟨leaf_adv320B1Span2p37_0_11_valid,⟨⟨leaf_adv320B1Span2p37_0_12_valid,leaf_adv320B1Span2p37_0_13_valid⟩,leaf_adv320B1Span2p37_0_14_valid⟩⟩⟩,leaf_adv320B1Span2p37_0_15_valid⟩,⟨⟨leaf_adv320B1Span2p37_0_16_valid,leaf_adv320B1Span2p37_0_17_valid⟩,leaf_adv320B1Span2p37_0_18_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span2p37_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p37_0.orders model_adv320B1Span2p37_0.signs := by
    simpa only [model_adv320B1Span2p37_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p37_0.orders model_adv320B1Span2p37_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p37_0.orders model_adv320B1Span2p37_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p37_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p37_0_0_valid
    · exact cap_adv320B1Span2p37_0_1_valid
    · exact cap_adv320B1Span2p37_0_2_valid
    · exact cap_adv320B1Span2p37_0_3_valid
    · exact cap_adv320B1Span2p37_0_4_valid
    · exact cap_adv320B1Span2p37_0_5_valid
    · exact cap_adv320B1Span2p37_0_6_valid
    · exact cap_adv320B1Span2p37_0_7_valid
    · exact cap_adv320B1Span2p37_0_8_valid
    · exact cap_adv320B1Span2p37_0_9_valid
    · exact cap_adv320B1Span2p37_0_10_valid
    · exact cap_adv320B1Span2p37_0_11_valid
    · exact cap_adv320B1Span2p37_0_12_valid
  have hExtra : model_adv320B1Span2p37_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p37_0.extra.bound := by
    simp only [model_adv320B1Span2p37_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p37_0.signs i (model_adv320B1Span2p37_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p37_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p37_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p37_0 valid_adv320B1Span2p37_0
private def model_adv320B1Span2p37_1 : ChartReplay 64 79 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 78840277566768475297251390847843228073859562499679957082541537171634393787622894694561918622822401071906383337527543101342225992411484259087959320815099521660252692068797599052631596218490710744347750247001420428500493485574564919749533403260420653318477489880273605395695157612108252735120457639590560023376008769613674237648201031005550383256124056604161091906276242410258791371447220773013976515376076243859918897667400291845729612679097075625710104040317709154074180803140344114210075586599454842713776742970582640438507398874533369457570695772765438376959480767134199254777204420999308540596107574495247214810617905532209550279832396229870338090922653405222743346970302193569576395895307609425553550809469422169894453923354789126856372909285516818858936428629853462946780092116911853753306268597717514705244909062979816427761424525744993030876566150542705139550612009993859307825567293837878335082279610241917819186149858049808499073896832436303421928303282859317916925546134555738203816220629179449483040201146957770308869122644708672724363387334697409348893681898046165880665353407208774543144198693478992098337387873937541402060854542684645186002009153105555728181692600786073420187022186731330848048051327203897961811458558388093477929877552056796246883602250679047530668328571911527398466787262862631677914298825242386873881362820727486874930556612498303065455654914798633223258941723346675894635903949811609153899365365079813956908583645246814928320672853315824298684665074102072673797544946906891297875170196192587136339346730441440091029587043764058342115966063958253419743958099194898866204011081882695699043521842631150160030875715255204285066663078211896460734143167513921031748668994196899758699256494185061002243045902929218816456484971846744016693209350799463400667206388895012764853178602114507961977872076738221309765926374665886598802625491731592417900364484082843515723986309616508333433689751750086376306972041741670948236750449969266844286038943196955837494942889707177755983859320636870128764916515603860546381048930027 j.val
  caps := ![cap_adv320B1Span2p37_0_0,cap_adv320B1Span2p37_0_4,cap_adv320B1Span2p37_0_3,cap_adv320B1Span2p37_0_5,cap_adv320B1Span2p37_0_6,cap_adv320B1Span2p37_0_7,cap_adv320B1Span2p37_0_8,cap_adv320B1Span2p37_0_9,cap_adv320B1Span2p37_0_10,cap_adv320B1Span2p37_0_11,cap_adv320B1Span2p37_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span2p37_1_0 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3547529646014107292312530779297639876255821437866430506669018038448946167544231747798113503756555238041673339039616142499995509983903068486017802319012796971021741682302130026706574435205588950309927719803214491770102157749316689589408568921260288 (-2042964102193677171/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_1 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3532833811048804829656776320903709477540357773343630227355599296092820120045892626894366066962675794908464501890780883989689237980928590081892474653346493116558265841285918341229443362790024975642810452290570796071732288859344228410777918498898176 (-101725050009481689/25000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_2 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3546744331033047576004112012015800708386380003054611653959673786994427652141659600580319806976882011855519820805711485368360917810828869364862549726806052713769297051267679059611322325798557256015314329232522668390356532743464574419649023303778432 (-1021255926086352237/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_3 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3436947685363199257653384243245712231723460478685417302215861628876950124769847784983555963496871326135656152159547598260045730000857991458604619365345532295245818358293353467010902093090416709842816679200450506162216885765008234195502824742420739 (-1979281752664588347/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_4 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3527821105151956578915722826947558484361034215388825888798983269395971383551466787081187879539122310558474893399424166913190767825473842301168928508348371260346039650927469171425263426704298531337936585944970441694274525656038557640633301509251202 (-253951787203445853/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_5 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 2861062430925293913985010126395857463366493233885406008683949149399593591177314383447765200231371984407811073899017440117943825080065645373609906474669341145722515509011444622284706746025909800231528239978171321463972425604492481300540255979667713 (-329527782140875137/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_6 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3172618919615692471279779024762156244595962525831845673055301902465515837180974861554070776175992389605613598383126955866231795340530111412480971873926293701752584592883669511126038149211071203930276871112830085083372981503098226031384289215742209 (-57095598621663860727/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_7 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3517229459117022512953585365007558507541032056673939374344749800291531518073526891512227705991313834458123946237355030556635188337573695186498955488506972868953019926250596786750296691854199299890838674198906147893618903648990024134777583977070849 (-506378687110837911/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_8 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3544775313255494370355901482228190149122875824514914037109961300566052297959431258393644620108668825339160111622539364255345640442114932034882096632875437178088879777213089687396304819965218393500079315430756214246063907903780279318330762238066951 (-2041377906676824303/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_9 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3481142659897973723109515040611484848875201265819303080458131507725312483172130727985770110298405740890988713642523330194021661241192508265928716930476788653108902519091292751863217822039546995370417798971523230256206606267125962754813995006525703 (-63805149307383357/15625000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_10 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3521224667686504322365716874790265748711808824847144448086482532042721640508565026236389935540704455312100326960709987708687305671241642675849638376844988477872585311386418147650998973705699656673897591603795157413393039173485711094753265805349128 (-20278154864847789/5000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_11 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3514145476394884678269299766558072580672835280092139760944329478924337924078851588212480231983598734792459361397976021103807397853108229322867341814295620267033150891707238047224942099533648360522741799296540012481419626951428045187780127988977794 (-1011869369514091647/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_12 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3386075527875699262329344921250898460226435902411091597035298058634021927580925243477962275206061949044350663151997846435109840975454145599482367571644392071366330907700833069675402729847059232516666933530751701763215339389818352054521012771062025 (-5076492169541325411/1250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p37_1_13 : ReplayLeaf 79 11 := (decodeReplayLeaf 16 3423832065630763164363771378334806747071728414612995176643051090955341312947914459164374055227165125208941719294553684744326771026886484907470251699259858760914537864935260741005080005814141469091851369739193552668244941897284199058397706632528137 (-394345740702379023/100000000000000000:ℚ) true)

private def tree_adv320B1Span2p37_1 : ChartTree 79 11 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv320B1Span2p37_1_0)
                      (.leaf leaf_adv320B1Span2p37_1_1))
                    (.leaf leaf_adv320B1Span2p37_1_2))
                  (.leaf leaf_adv320B1Span2p37_1_3))
                (.leaf leaf_adv320B1Span2p37_1_4))
              (.leaf leaf_adv320B1Span2p37_1_5))
            (.leaf leaf_adv320B1Span2p37_1_6))
          (.leaf leaf_adv320B1Span2p37_1_7))
        (.split 1 false
          (.leaf leaf_adv320B1Span2p37_1_8)
          (.leaf leaf_adv320B1Span2p37_1_9)))
      (.leaf leaf_adv320B1Span2p37_1_10))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span2p37_1_11)
        (.leaf leaf_adv320B1Span2p37_1_12))
      (.leaf leaf_adv320B1Span2p37_1_13))

private theorem support_adv320B1Span2p37_1 : ∀ j, ((model_adv320B1Span2p37_1.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p37_1_0_valid : leaf_adv320B1Span2p37_1_0.Valid model_adv320B1Span2p37_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span2p37_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_1_valid : leaf_adv320B1Span2p37_1_1.Valid model_adv320B1Span2p37_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span2p37_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_2_valid : leaf_adv320B1Span2p37_1_2.Valid model_adv320B1Span2p37_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span2p37_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_3_valid : leaf_adv320B1Span2p37_1_3.Valid model_adv320B1Span2p37_1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span2p37_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_4_valid : leaf_adv320B1Span2p37_1_4.Valid model_adv320B1Span2p37_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span2p37_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_5_valid : leaf_adv320B1Span2p37_1_5.Valid model_adv320B1Span2p37_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p37_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_6_valid : leaf_adv320B1Span2p37_1_6.Valid model_adv320B1Span2p37_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span2p37_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_7_valid : leaf_adv320B1Span2p37_1_7.Valid model_adv320B1Span2p37_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span2p37_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_8_valid : leaf_adv320B1Span2p37_1_8.Valid model_adv320B1Span2p37_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span2p37_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_9_valid : leaf_adv320B1Span2p37_1_9.Valid model_adv320B1Span2p37_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span2p37_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_10_valid : leaf_adv320B1Span2p37_1_10.Valid model_adv320B1Span2p37_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span2p37_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_11_valid : leaf_adv320B1Span2p37_1_11.Valid model_adv320B1Span2p37_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span2p37_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_12_valid : leaf_adv320B1Span2p37_1_12.Valid model_adv320B1Span2p37_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span2p37_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p37_1_13_valid : leaf_adv320B1Span2p37_1_13.Valid model_adv320B1Span2p37_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p37_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span2p37_1_13 (by decide +kernel)

private theorem valid_adv320B1Span2p37_1 : tree_adv320B1Span2p37_1.Valid model_adv320B1Span2p37_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p37_1_0_valid,leaf_adv320B1Span2p37_1_1_valid⟩,leaf_adv320B1Span2p37_1_2_valid⟩,leaf_adv320B1Span2p37_1_3_valid⟩,leaf_adv320B1Span2p37_1_4_valid⟩,leaf_adv320B1Span2p37_1_5_valid⟩,leaf_adv320B1Span2p37_1_6_valid⟩,leaf_adv320B1Span2p37_1_7_valid⟩,⟨leaf_adv320B1Span2p37_1_8_valid,leaf_adv320B1Span2p37_1_9_valid⟩⟩,leaf_adv320B1Span2p37_1_10_valid⟩,⟨⟨leaf_adv320B1Span2p37_1_11_valid,leaf_adv320B1Span2p37_1_12_valid⟩,leaf_adv320B1Span2p37_1_13_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span2p37_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p37_1.orders model_adv320B1Span2p37_1.signs := by
    simpa only [model_adv320B1Span2p37_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p37_1.orders model_adv320B1Span2p37_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p37_1.orders model_adv320B1Span2p37_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p37_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p37_0_0_valid
    · exact cap_adv320B1Span2p37_0_4_valid
    · exact cap_adv320B1Span2p37_0_3_valid
    · exact cap_adv320B1Span2p37_0_5_valid
    · exact cap_adv320B1Span2p37_0_6_valid
    · exact cap_adv320B1Span2p37_0_7_valid
    · exact cap_adv320B1Span2p37_0_8_valid
    · exact cap_adv320B1Span2p37_0_9_valid
    · exact cap_adv320B1Span2p37_0_10_valid
    · exact cap_adv320B1Span2p37_0_11_valid
    · exact cap_adv320B1Span2p37_0_12_valid
  have hExtra : model_adv320B1Span2p37_1.extra.eval (chartPoint p X)≤model_adv320B1Span2p37_1.extra.bound := by
    simp only [model_adv320B1Span2p37_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p37_1.signs i (model_adv320B1Span2p37_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p37_1 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p37_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p37_1 valid_adv320B1Span2p37_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p37_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span2p37_1 p ha hb X h

#print axioms solution
