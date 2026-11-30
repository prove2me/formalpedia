-- Prove2me | solution 1 for Hlawka320.advB1Span3p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:11:14.271376+00:00
-- url     : https://prove2.me/submissions/b921f5fa-326d-488b-98e5-cea0f59e19d7

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span3N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridAdverse375BLower320B1Span3N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span3N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span3N128 : supportGridAdverse375BLower320B1Span3N128.Valid (33/23:ℚ) (33/23:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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
private def cap_adv320B1Span3p14_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_0_valid : cap_adv320B1Span3p14_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_1_valid : cap_adv320B1Span3p14_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_2_valid : cap_adv320B1Span3p14_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_3_valid : cap_adv320B1Span3p14_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1758297070713/2000000000000:ℚ),(7604103/25000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_4_valid : cap_adv320B1Span3p14_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7159076458453/10000000000000:ℚ),(6522733/12500000:ℚ),(1078253/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_5_valid : cap_adv320B1Span3p14_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8571662808453/10000000000000:ℚ),(30230121/100000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_6_valid : cap_adv320B1Span3p14_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6980152895301/10000000000000:ℚ),(51943549/100000000:ℚ),(8950141/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_7_valid : cap_adv320B1Span3p14_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_8_valid : cap_adv320B1Span3p14_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_9_valid : cap_adv320B1Span3p14_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_10_valid : cap_adv320B1Span3p14_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p14_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p14_0_11_valid : cap_adv320B1Span3p14_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p14_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p14_0 : ChartReplay 128 79 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 79665286709341453276000961616883775048713321752452826063149984992000880750803730898784128390342463604031900636645319188436619087763694222718761148146603542647262894750255717528448764923447979608779504866109723021580441606185043129050466529030073200012211978314381281641875661664436509765818277936358337923242507111372759873726389435482616066374631081699804411491591656266987516774821513519225392380140639200788797542841525323467876327726434520965177260607870486016528117196757047397000147959507606560716908940537821808558766767027904636441040016226892849241982857310579718740562471178925649314655371418871641853611376134969423219943802179597729989617144032948338982753911274023332045292695512682387794810522350309715962456891068656329541928169830119296391771582950366253864126954991821904688581951330621504873561913792857169960559929418451145550762041127771584941114966126377896537229543562770821949349584294811501839140982687367532196397960131855577581931154750130041785036031640373995946576606108094996656552575277756307497133052920284988950146822478769191109816378703646698900976575465553148225299871365075960531588455403426152034672122318115248626237805106530330856764778994073599786128343732304166110478548648159855901591706717332577193200787882017949632384559890110643032823801340571993411150422747256357556985214132160840711254159212964658800517428974574754202891576442449746494768115074140492936763013347621934164365563880480536700158223956093023801401893102588009557270211959130254534519760634143458059335482008885572044930375804399706771566779299709288047166988918088014854531745270113951701374867044333486504718471475645397584681600367730675710483186880088118103685842381123955913780736646649792442199582834019976373899965879111245675755705202958856698756032616283957232171373249191025664683090451324462489843917033655847263686063262350032284388683881351437775019176723570710726565784755782749430361794278814536160369470660502969412242906405523631225319040744667613447021317298470206123006402097475661084429863261576372716322645484166 j.val
  caps := ![cap_adv320B1Span3p14_0_0,cap_adv320B1Span3p14_0_1,cap_adv320B1Span3p14_0_2,cap_adv320B1Span3p14_0_3,cap_adv320B1Span3p14_0_4,cap_adv320B1Span3p14_0_5,cap_adv320B1Span3p14_0_6,cap_adv320B1Span3p14_0_7,cap_adv320B1Span3p14_0_8,cap_adv320B1Span3p14_0_9,cap_adv320B1Span3p14_0_10,cap_adv320B1Span3p14_0_11]
  extra := asRow 0 0

private def leaf_adv320B1Span3p14_0_0 : ReplayLeaf 79 12 := (decodeReplayLeaf 12 9106608713646954119288619871494792465784666548899848964497650117952468169219518629264009856674102736034444097794316479993981603002435032902347946244038650150626623002594414928536502528 (-509887892269876390473/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_1 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3249288426785160268785535207289531566456165221512449801728593985047924268454282173989008517151148735939278783537193701859649350525942209455950166539102238619541119932279911550992626312607119419168578604288855806567513869283744047337063557867208960 (-408327296637240687/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_2 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3160244335080973020421949545213350095380871826691521816684802932347634269623294150086684186563609723999809745732580033933758668235386756983390358025640670121337129207612729950578567285162601579015366511789855550010215060216652783005508805289279746 (-40581688255575753/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_3 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3051114308525892834318562273781238818014495304486720840719066518205223449673920771454456975560076378632522968418287248343856667614659249262204237851020361974442290563921832188814088029778180570273582541606191474948843541384226146564505953005277314 (-2028358287582847659/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_4 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2523155121308067069540697880760948698330958370577688052699002561168394936727768149949359472344528350024250376572882481000669159706001285067047728916989962040900331525893137075883044666168486648746325239355932362887773931864605321991643439382626563 (-2031414486029513996241/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_5 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2934075157304681523675722637563478406079290201166080092870761321900791846712893764384712344178429820622084672030658097044044108777680718669951177286080427704807832192167513532711218778179338947806035856954581941149432826439995978577111221709013254 (-1009679285012704161729/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_6 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2961410395956026689325543088679542397948766253591307195554950835833664330347166851439401112276106792848119372822308851812946124187638475693637836135110225364706629133892123923337241528711813903444152673512337410585295366707168922714725290659893378 (-252234395993724336123/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_7 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2883436484510058273111998476985551245111153111043304829690363683920532798792323587753707812219805553992246778878657305713557727955917905026442008325884666651824293393871111603660701356335027704096199099988262761682376628909603766487969804152590466 (-1009340729376352884549/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_8 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2983996315280622417745650089534899345545912387099700354447784808809413756726987840839575306472791969538702356370035845846375958184503169678993441920474065958518850991261507979101399374229863094994919762232340628103671245651597607581109220141604994 (-2018920865260752159/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_9 : ReplayLeaf 79 12 := (decodeReplayLeaf 12 15348299319794805588514043336672410348417019800187646784199967734783954353146370905288099507445398148765336803425337768059231154967019070870924763592948662028043780353464565140064379010 (-6312033039802259817/1562500000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_10 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2883149317091610256625837403747489780531399118109330141130962780135956182523113990788971609476231269730076049839798997176383453740339920864754368526927853438909852964376348452224082181660886498499363529303664017936206269341518576135915242008264960 (-489911983648312455873/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_11 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2889694155586001476923892116839080885439297053838999332323195256627839678828288239831426981077494557802873544083559995087135176146052028429310996643992844906063588842515027694672487803723566905188351572530888962680914685781584792139178216951091329 (-245971854948320627781/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_12 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2896419160704738217805684115282452765088883407229060590156918177257048939128725240918504573768897056453366196314098926893791516285828933529853751585758290097745372294357904894228590688655555108113712231291748776410681756494356629272228954516979970 (-245282283499777316637/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_13 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2474920684467398950030562184240690485884361091468637549030544366520070746461590192682147792878252899867804535262702963965931910975500356850038517282191095043852311810954251422507708278191864148537901609920068484260569308689314202590223432941797634 (-255279550684922722257/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_14 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2883554190592956927662584367038655088764794610269009408332894741741608784871545404251634136671069073350012235839326893240812206884500343269522614055715250575300194402653163097933608467471935755777702056741452057396482424397545724016406112106406018 (-979846070491683415503/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_15 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2887295441581498392952555555407889136277582974756096571476384804918301488660578102118296973596312547669912107625475765417053957134161909833910029356704819291416692587788068500380164467998761815752201793927162681990129103365730661630757653467857162 (-2458889211680720199/625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_16 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2896640872184630930495700679614833137534236975370195296039072597509807408929788135195991101357541016676641053328096497479182518008982183481398299679825149811371461814269471898380797091394016240077599599078086229165225891552854430242982363092050049 (-1964986591788481229691/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_17 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2471669246023428768801024899911044413529185930552580272692465246966498806131882106330579817898233219911621857600281868953539632332459374770558813590990537120817070825971025684975542574192190497131401989638208314620566906253404197192972376483283073 (-2042125949626820841/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_18 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 1909176906949415388280337344547280540981625966826101322461646474629422633052375673592551595405739650532704127998050072509465397590742620183805439676518920962696241467934714587892261899625685063411832267988473413003245834133376757811004906658930818 (-497070125404639075953/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_0_19 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2033683088270471729433879270747210780579612240171023006211322715766960453955748309810639327396770841303325446675623231475943684470896736728596314658908314634550434896989576586325791171328519966913979938368611201181562464572022155872607536635150602 (-2038680574015747191/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p14_0 : ChartTree 79 12 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p14_0_0)
          (.leaf leaf_adv320B1Span3p14_0_1))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p14_0_2)
          (.split 1 true
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p14_0_3)
                (.leaf leaf_adv320B1Span3p14_0_4))
              (.split 0 false
                (.leaf leaf_adv320B1Span3p14_0_5)
                (.leaf leaf_adv320B1Span3p14_0_6)))
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p14_0_7)
                (.leaf leaf_adv320B1Span3p14_0_8))
              (.leaf leaf_adv320B1Span3p14_0_9)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p14_0_10)
          (.leaf leaf_adv320B1Span3p14_0_11))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p14_0_12)
          (.leaf leaf_adv320B1Span3p14_0_13))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p14_0_14)
          (.leaf leaf_adv320B1Span3p14_0_15))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p14_0_16)
          (.leaf leaf_adv320B1Span3p14_0_17)))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p14_0_18)
        (.leaf leaf_adv320B1Span3p14_0_19)))

private theorem support_adv320B1Span3p14_0 : ∀ j, ((model_adv320B1Span3p14_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p14_0_0_valid : leaf_adv320B1Span3p14_0_0.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p14_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_1_valid : leaf_adv320B1Span3p14_0_1.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p14_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_2_valid : leaf_adv320B1Span3p14_0_2.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p14_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_3_valid : leaf_adv320B1Span3p14_0_3.Valid model_adv320B1Span3p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p14_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_4_valid : leaf_adv320B1Span3p14_0_4.Valid model_adv320B1Span3p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p14_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_5_valid : leaf_adv320B1Span3p14_0_5.Valid model_adv320B1Span3p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p14_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_6_valid : leaf_adv320B1Span3p14_0_6.Valid model_adv320B1Span3p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p14_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_7_valid : leaf_adv320B1Span3p14_0_7.Valid model_adv320B1Span3p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p14_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_8_valid : leaf_adv320B1Span3p14_0_8.Valid model_adv320B1Span3p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p14_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_9_valid : leaf_adv320B1Span3p14_0_9.Valid model_adv320B1Span3p14_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p14_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_10_valid : leaf_adv320B1Span3p14_0_10.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p14_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_11_valid : leaf_adv320B1Span3p14_0_11.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p14_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_12_valid : leaf_adv320B1Span3p14_0_12.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p14_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_13_valid : leaf_adv320B1Span3p14_0_13.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p14_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_14_valid : leaf_adv320B1Span3p14_0_14.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p14_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_15_valid : leaf_adv320B1Span3p14_0_15.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p14_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_16_valid : leaf_adv320B1Span3p14_0_16.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p14_0_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_17_valid : leaf_adv320B1Span3p14_0_17.Valid model_adv320B1Span3p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p14_0_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_18_valid : leaf_adv320B1Span3p14_0_18.Valid model_adv320B1Span3p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p14_0_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_0_19_valid : leaf_adv320B1Span3p14_0_19.Valid model_adv320B1Span3p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_adv320B1Span3p14_0_19 (by decide +kernel)

private theorem valid_adv320B1Span3p14_0 : tree_adv320B1Span3p14_0.Valid model_adv320B1Span3p14_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p14_0_0_valid,leaf_adv320B1Span3p14_0_1_valid⟩,⟨leaf_adv320B1Span3p14_0_2_valid,⟨⟨⟨leaf_adv320B1Span3p14_0_3_valid,leaf_adv320B1Span3p14_0_4_valid⟩,⟨leaf_adv320B1Span3p14_0_5_valid,leaf_adv320B1Span3p14_0_6_valid⟩⟩,⟨⟨leaf_adv320B1Span3p14_0_7_valid,leaf_adv320B1Span3p14_0_8_valid⟩,leaf_adv320B1Span3p14_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p14_0_10_valid,leaf_adv320B1Span3p14_0_11_valid⟩,⟨leaf_adv320B1Span3p14_0_12_valid,leaf_adv320B1Span3p14_0_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p14_0_14_valid,leaf_adv320B1Span3p14_0_15_valid⟩,⟨leaf_adv320B1Span3p14_0_16_valid,leaf_adv320B1Span3p14_0_17_valid⟩⟩,⟨leaf_adv320B1Span3p14_0_18_valid,leaf_adv320B1Span3p14_0_19_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p14_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p14_0.orders model_adv320B1Span3p14_0.signs := by
    simpa only [model_adv320B1Span3p14_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p14_0.orders model_adv320B1Span3p14_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p14_0.orders model_adv320B1Span3p14_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p14_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p14_0_0_valid
    · exact cap_adv320B1Span3p14_0_1_valid
    · exact cap_adv320B1Span3p14_0_2_valid
    · exact cap_adv320B1Span3p14_0_3_valid
    · exact cap_adv320B1Span3p14_0_4_valid
    · exact cap_adv320B1Span3p14_0_5_valid
    · exact cap_adv320B1Span3p14_0_6_valid
    · exact cap_adv320B1Span3p14_0_7_valid
    · exact cap_adv320B1Span3p14_0_8_valid
    · exact cap_adv320B1Span3p14_0_9_valid
    · exact cap_adv320B1Span3p14_0_10_valid
    · exact cap_adv320B1Span3p14_0_11_valid
  have hExtra : model_adv320B1Span3p14_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p14_0.extra.bound := by
    simp only [model_adv320B1Span3p14_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p14_0.signs i (model_adv320B1Span3p14_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p14_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p14_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p14_0 valid_adv320B1Span3p14_0
private def model_adv320B1Span3p14_1 : ChartReplay 128 79 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 80597084073837796366476922746467970795518742489053505094765211446773778297595739857954702943745881212334800099005280296736243005990943824385630187509792450805754793397482687389984749002846835289637238861372023682623900464547265763587889868921000266734145957418226061314094429663380437543564665924290707667060930076902523884420495466408870119281553173424740151046610140184806284561728058906383923393866765283339446854279648412587777457979609077638830528319562258822434614879486199537783462784664496939409989817120676188895725202344676348362130641134585059284745379828138913213064484150623052694106445436623237401436079508401291532667283745594101693935119580794954401464118813775452808349528253826014106782881002072490489290842437213138941840564428058741668413013131921906759752857124717902962079346318469394898437410445405931292469388929314214244016050713579529631414843289575360516698181834698711908983036652018526035574699914224259258910588391637464479316805328826179053911411661467040479586531722718998647667761735985200704078134223161195276795985777224909262825822059952354943630290818999504835469855922133083526415457619134078212673224505123294775218055565081210707813029439323674755194826955074422135095274964585401380230218780117133491830960924256866560972940376170619222004676054186183207231506469041752035932315149697605028426449093182104055157803088910471221962473443805282243788522662181455176910046119893478328106054197776369532229308958561940927003779725039298951399159434690425370921560201919593175316278565576402845364365051739572075078027719157573597728176784723478567976278911587755392248389314097172994360692145234038414978365759052170820321636480499656105656113242028489521298892573349697372230654362914367656276478347808558530258563369227352404596884939519105256117889256578415009155023226724106695307780929833912029608870541079274951861683822002500762489573747875259943020013708398768055205784438673104439620146819640226469971681728619589139482363017500351580651245756155506088487842225790394793009844603092312357158172357078 j.val
  caps := ![cap_adv320B1Span3p14_0_0,cap_adv320B1Span3p14_0_2,cap_adv320B1Span3p14_0_4,cap_adv320B1Span3p14_0_3,cap_adv320B1Span3p14_0_5,cap_adv320B1Span3p14_0_6,cap_adv320B1Span3p14_0_1,cap_adv320B1Span3p14_0_7,cap_adv320B1Span3p14_0_8,cap_adv320B1Span3p14_0_9,cap_adv320B1Span3p14_0_10,cap_adv320B1Span3p14_0_11]
  extra := asRow 0 0

private def leaf_adv320B1Span3p14_1_0 : ReplayLeaf 79 12 := (decodeReplayLeaf 11 1960224910296492473593700558577776304822823120043996422466053144530243678619518594938887699952834193722036518284701642503673823685170491999176144342326283171910734020864 (-1014695702617346977887/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_1 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3198242744640818019900834705360297553825963566895508956741319889376848933558152205551954296881870328721749150068062735804831693137225529757893426771406806508573167380845730561230519365668322925452787513263124836907783702370633979407958969193562369 (-2035314395043279132123/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_2 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3143271060623665649347548151981993498559979649586982904020470947460708013826137838512451905507032437725128002398336060053554264506588965052899489623393022231165091197538750094311339608394029751836381060983985601090027364654277028492805219717185792 (-2027565362133093453123/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_3 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3073511205269475552298369043549164240105975227674609044318862488605965784996442697019489291909286554875869638046512876154854141942893375698525120274975924276938967141992291324153792020792538846237342750845986152385105241902121959385126216066658434 (-2028720227113092309/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_4 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3104653150847917038062480238682910617323406394927845219868145381688088124933479325483070421636543738197071797070816487921859595674252604402150626997588976882364377187472812363879704825182739939118508010475054580517310631029265793860748854231027842 (-407113683826964337/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_5 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2998944831527227599222938927549425833856267737070985094139994357907682656429175522315527735946179817210048178829739091290279644435529382544870204547828342457768844277081815370916982531941181355674015514098719879545219259186611986078520347824718085 (-403677170057363082861/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_6 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3032621456091968102391777346071633030330385366351383527829364306021078473381898604323956557668766951288088986448482304467540340531439892871758680284191387822921077104834962217994091457646187141954784945533867466664387426138055577843409459848433794 (-202024677653615029161/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_7 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2994737522795531360920661544438001890202152188700370578024107927254907969687807762719364709734996808592018669704349761014763343423905504657062392873244625074076866015237426029471362830774835332930127651321343233017695012539765615164083717610729602 (-40377528914039421/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_8 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 3028376952342263526296996084961145439173008015209914565615693886564133237109737576713284492343582607191978909668983164929235585113315011821395280244735781773990713747617062623061312288038169175407772606101209477885556729121256499247955865134178434 (-2019586430056933194429/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_9 : ReplayLeaf 79 12 := (decodeReplayLeaf 13 30163789415421905119537820295311626769090305656692547564905959578317300722498479460689316568051924182004516643402481539215153291051645447267698983713069886874360770113980125412318342004633552761880840 (-2020808611456458571293/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_10 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2870281012972613057313165926994337436304365938287883769447909750329558523216550304968660375697237930114707878925889526452261654356456133417437692576298063972135990937280087311404916018193969385958626102355512921055980062609635536716175711068856576 (-979936684681668050457/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_11 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2889167877337500098598784248007308887946756403955512606727820064778437440220792492140092517960111505581953371097589901409246668602367797327484221276070471581806557395107331002890843610283947392097397263718739126991435778665007619933624675657658497 (-1967458176905945559/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_12 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2885059885555150479824669385821947082663183772814487691979129125193842433178561624481555648362138447848613591023885454352947294088372637540157735356485732731002820480038940858815081796329761364090581012584381131701327392727287490824498907987489025 (-392462265113998893/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_13 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2491184987499516467894301174198459757437412814492332271846156829448983907680016747250704419176018391394504479162411770099374203029860068716929546116718722828386582226691216010835227345917814044846055710200016449549230643873029783646075494248710401 (-2041181929876197009/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_14 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2869470718984361686953741978654310184398388488303244225366230250550450267795578413231809915843603556369060244416374906669915121234670035336619158719455869803051185265768846848692223191131323431450524099312326229927871590243498301645070773724446850 (-1960180221034955991/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_15 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2887248609198880560914681959202963438472519515038135192831435706710008132509567318603970728796433760045392113049638220166412343631594288896750843502985484141671512877812884897137516390863910312154620146303628620974509708603357800257666551222862090 (-393438868389041847/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_16 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2886005831962021086503660336756640894055197511650713494547410292668764828372899388130995860392645547313259505897602165537210094376928140706968216632146107261519817716203317090048572858183998052842660337024816993082575219300250064227860479080157313 (-392627093022781827/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_17 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 2449993875325960282668419552710197964379062399804699283552668981494986452755556768956377098116394792988579798004816800375958593880494177527202280627218396244366972048825933620262376912996192588235418067759302055457909777590750545579289392871092490 (-2040308727972974859/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_18 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 1862520679727897158135348101130750539364923908520622601612520706648415314104714597496569991507017072132112598591670152277126277312774169042785475229175147922408116260049704476543265524196450391426165931568093167570470265646806489883434429961048194 (-19890752117222731221/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p14_1_19 : ReplayLeaf 79 12 := (decodeReplayLeaf 16 1994508321148783291825254045616965956697632709522919124619292754954236538362407690458318244922246498458716470516087605659355193620745739572642347916534033016194239400011543902747560068051763654613512031976315530554266422734637259175981160058814730 (-1021347783435807279/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p14_1 : ChartTree 79 12 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p14_1_0)
          (.leaf leaf_adv320B1Span3p14_1_1))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p14_1_2)
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.leaf leaf_adv320B1Span3p14_1_3)
                (.leaf leaf_adv320B1Span3p14_1_4))
              (.split 0 false
                (.leaf leaf_adv320B1Span3p14_1_5)
                (.leaf leaf_adv320B1Span3p14_1_6)))
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p14_1_7)
                (.leaf leaf_adv320B1Span3p14_1_8))
              (.leaf leaf_adv320B1Span3p14_1_9)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p14_1_10)
          (.leaf leaf_adv320B1Span3p14_1_11))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p14_1_12)
          (.leaf leaf_adv320B1Span3p14_1_13))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p14_1_14)
          (.leaf leaf_adv320B1Span3p14_1_15))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p14_1_16)
          (.leaf leaf_adv320B1Span3p14_1_17)))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p14_1_18)
        (.leaf leaf_adv320B1Span3p14_1_19)))

private theorem support_adv320B1Span3p14_1 : ∀ j, ((model_adv320B1Span3p14_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p14_1_0_valid : leaf_adv320B1Span3p14_1_0.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p14_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_1_valid : leaf_adv320B1Span3p14_1_1.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p14_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_2_valid : leaf_adv320B1Span3p14_1_2.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p14_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_3_valid : leaf_adv320B1Span3p14_1_3.Valid model_adv320B1Span3p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p14_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_4_valid : leaf_adv320B1Span3p14_1_4.Valid model_adv320B1Span3p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p14_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_5_valid : leaf_adv320B1Span3p14_1_5.Valid model_adv320B1Span3p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p14_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_6_valid : leaf_adv320B1Span3p14_1_6.Valid model_adv320B1Span3p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p14_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_7_valid : leaf_adv320B1Span3p14_1_7.Valid model_adv320B1Span3p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p14_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_8_valid : leaf_adv320B1Span3p14_1_8.Valid model_adv320B1Span3p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p14_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_9_valid : leaf_adv320B1Span3p14_1_9.Valid model_adv320B1Span3p14_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p14_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_10_valid : leaf_adv320B1Span3p14_1_10.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p14_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_11_valid : leaf_adv320B1Span3p14_1_11.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p14_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_12_valid : leaf_adv320B1Span3p14_1_12.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p14_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_13_valid : leaf_adv320B1Span3p14_1_13.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p14_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_14_valid : leaf_adv320B1Span3p14_1_14.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p14_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_15_valid : leaf_adv320B1Span3p14_1_15.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p14_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_16_valid : leaf_adv320B1Span3p14_1_16.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p14_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_17_valid : leaf_adv320B1Span3p14_1_17.Valid model_adv320B1Span3p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p14_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_18_valid : leaf_adv320B1Span3p14_1_18.Valid model_adv320B1Span3p14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p14_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p14_1_19_valid : leaf_adv320B1Span3p14_1_19.Valid model_adv320B1Span3p14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_adv320B1Span3p14_1_19 (by decide +kernel)

private theorem valid_adv320B1Span3p14_1 : tree_adv320B1Span3p14_1.Valid model_adv320B1Span3p14_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p14_1_0_valid,leaf_adv320B1Span3p14_1_1_valid⟩,⟨leaf_adv320B1Span3p14_1_2_valid,⟨⟨⟨leaf_adv320B1Span3p14_1_3_valid,leaf_adv320B1Span3p14_1_4_valid⟩,⟨leaf_adv320B1Span3p14_1_5_valid,leaf_adv320B1Span3p14_1_6_valid⟩⟩,⟨⟨leaf_adv320B1Span3p14_1_7_valid,leaf_adv320B1Span3p14_1_8_valid⟩,leaf_adv320B1Span3p14_1_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p14_1_10_valid,leaf_adv320B1Span3p14_1_11_valid⟩,⟨leaf_adv320B1Span3p14_1_12_valid,leaf_adv320B1Span3p14_1_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p14_1_14_valid,leaf_adv320B1Span3p14_1_15_valid⟩,⟨leaf_adv320B1Span3p14_1_16_valid,leaf_adv320B1Span3p14_1_17_valid⟩⟩,⟨leaf_adv320B1Span3p14_1_18_valid,leaf_adv320B1Span3p14_1_19_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p14_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p14_1.orders model_adv320B1Span3p14_1.signs := by
    simpa only [model_adv320B1Span3p14_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p14_1.orders model_adv320B1Span3p14_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p14_1.orders model_adv320B1Span3p14_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p14_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p14_0_0_valid
    · exact cap_adv320B1Span3p14_0_2_valid
    · exact cap_adv320B1Span3p14_0_4_valid
    · exact cap_adv320B1Span3p14_0_3_valid
    · exact cap_adv320B1Span3p14_0_5_valid
    · exact cap_adv320B1Span3p14_0_6_valid
    · exact cap_adv320B1Span3p14_0_1_valid
    · exact cap_adv320B1Span3p14_0_7_valid
    · exact cap_adv320B1Span3p14_0_8_valid
    · exact cap_adv320B1Span3p14_0_9_valid
    · exact cap_adv320B1Span3p14_0_10_valid
    · exact cap_adv320B1Span3p14_0_11_valid
  have hExtra : model_adv320B1Span3p14_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p14_1.extra.bound := by
    simp only [model_adv320B1Span3p14_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p14_1.signs i (model_adv320B1Span3p14_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p14_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p14_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p14_1 valid_adv320B1Span3p14_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p14_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p14_1 p ha hb X h

#print axioms solution
