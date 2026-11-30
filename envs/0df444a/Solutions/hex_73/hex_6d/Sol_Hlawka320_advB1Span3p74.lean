-- Prove2me | solution 1 for Hlawka320.advB1Span3p74
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:43:51.264055+00:00
-- url     : https://prove2.me/submissions/d5a54173-2286-477c-b595-7cfad8073054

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
private def cap_adv320B1Span3p74_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_0_valid : cap_adv320B1Span3p74_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_1_valid : cap_adv320B1Span3p74_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_2_valid : cap_adv320B1Span3p74_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_3_valid : cap_adv320B1Span3p74_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_4_valid : cap_adv320B1Span3p74_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_5_valid : cap_adv320B1Span3p74_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_6_valid : cap_adv320B1Span3p74_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_7_valid : cap_adv320B1Span3p74_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_8_valid : cap_adv320B1Span3p74_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_9_valid : cap_adv320B1Span3p74_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_10_valid : cap_adv320B1Span3p74_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_11_valid : cap_adv320B1Span3p74_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_12_valid : cap_adv320B1Span3p74_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p74_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p74_0_13_valid : cap_adv320B1Span3p74_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p74_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p74_0 : ChartReplay 128 54 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 546073786302091899842615442141014137594238928082410877452181778159571567474016730684290484592085288244679138728159708939286927870861797765628225311161918300531156529882420644454299804966827408141530729414880675176495320973154872736535747012656268984870059732082111990045786123353512277197106154525192243885114773873836998897912664972384585693858223183038314028941063771309613668908662268655195778435321915939799277751640099307840043948457979239312538870868857903373369883310457799245600112435811731050778658059928314007735565673690937501527641112703383843191083472794159475673531825470776295109550633654197871980268492145224297091162102088744023471808174559056713690510882200947417661730772257884718336512970050007613807379364788070470847881455363960575339235978664704697588060700060593933420076694862667420431123206773124213818300802681273274209317714647213887571589460673666420737032675223250328670274361316498157868738016337077355916804838843695265453891464625926077595339685193066053578921401656019989201566729573280450402407376710372381774235782236058345664886027531453376960289761647625224603020110931439555922114727926088378659753119590574261195037561835279835817060958831515468711137533449879581196220319806283424780341753317995760858659441257551213813444253118418591837244903477081162243332728088842338307055786592907541519979763419804658877699641979825356642615668281301808248339011082134 j.val
  caps := ![cap_adv320B1Span3p74_0_0,cap_adv320B1Span3p74_0_1,cap_adv320B1Span3p74_0_2,cap_adv320B1Span3p74_0_3,cap_adv320B1Span3p74_0_4,cap_adv320B1Span3p74_0_5,cap_adv320B1Span3p74_0_6,cap_adv320B1Span3p74_0_7,cap_adv320B1Span3p74_0_8,cap_adv320B1Span3p74_0_9,cap_adv320B1Span3p74_0_10,cap_adv320B1Span3p74_0_11,cap_adv320B1Span3p74_0_12,cap_adv320B1Span3p74_0_13]
  extra := asRow 0 0

private def leaf_adv320B1Span3p74_0_0 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3547286211393444872281402740991938783580929991241649022071101467540053590064574474125383112962064621056050885093707217263065418690288920048457710100647866382185376707201071419035914445148922130228316394998889511547796188496501922119179846963527808 (-2042823909428871471/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_1 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3514373387044445506750581335857454430837672210651976986963535512412842366603608755643031608023651297073577384298112339008673214166190588228512796919032294390833962455226212357664566386311726524555036522606452395563562125303625490370770991141495040 (-505967492679421801791/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_2 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3487647281930316315652617584368086481155563007245747940615421698261200778447965676795759206930860032669263992250086345960159855111966183581801438699897596274654396609244064145548759487949631461768789913263539201738839501279896996379601678546088064 (-502119711830823111/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_3 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3465113925313241857809386817578944957954527402960355597549002257076662682880284502020103687310805577784309935421057034397271537805146003858581482572373005561822550793276652557467146631416812214469437355665466007938815386853118625807754891324989570 (-249437780868032959701/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_4 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3295025197329019205306325057397514845285275671613114085631175778542652973198989131378896796139535079030259749814331382910025049394906845195062274117168564093261040375542137146332467072518413541503709579554344321150902889045765772538411592782774400 (-948775462488025509/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_5 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3108736971077947557782024851449239443557251549453432090605472374807298079715303017276713922239258063774699454180521692174962408789912503558422069742645308355680916440749601209130055382163278028657515549484496579804240895038638204615891315525001346 (-358054123503285033/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_6 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3378178098281757392193603430150093476804956515990224502877968502382281999540914372236876491265635302582477857033229266251381105116833916513231617094807284980092595130401625550631871084368836441184378593660683327790334070427973653977246498710470921 (-486359344613455694193/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_7 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3471133996281152369601191671575157997783775223887070698230913232389525660509223330090116735807704352516859638566025092757714678828032317794399948903430526181619354261700075193566302511048744972004683243129855302285460001150471007464870836238070025 (-1998969133002902343681/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_8 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3538895296637606456970318961182869452384605711864876479269491986371779197490455904570319956873002709061046106078463618405988951914081247574090583534601214214914280268538780704299300946497122225808338557751200782886547578628036651838181778054369410 (-2037991708058402003457/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_0_9 : ReplayLeaf 54 14 := (decodeReplayLeaf 16 3547266051068557400601099499217845065258092461320295188277408669530056791078947027629703700631531399318674350923544914838571577622577210963856019522445311564329685481782135084203456295455187334925836261666070522246855368475659381146036741096988937 (-408562459960094573217/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p74_0 : ChartTree 54 14 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_adv320B1Span3p74_0_0)
                    (.leaf leaf_adv320B1Span3p74_0_1))
                  (.leaf leaf_adv320B1Span3p74_0_2))
                (.leaf leaf_adv320B1Span3p74_0_3))
              (.leaf leaf_adv320B1Span3p74_0_4))
            (.leaf leaf_adv320B1Span3p74_0_5))
          (.leaf leaf_adv320B1Span3p74_0_6))
        (.leaf leaf_adv320B1Span3p74_0_7))
      (.leaf leaf_adv320B1Span3p74_0_8))
    (.leaf leaf_adv320B1Span3p74_0_9)

private theorem support_adv320B1Span3p74_0 : ∀ j, ((model_adv320B1Span3p74_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p74_0_0_valid : leaf_adv320B1Span3p74_0_0.Valid model_adv320B1Span3p74_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv320B1Span3p74_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_1_valid : leaf_adv320B1Span3p74_0_1.Valid model_adv320B1Span3p74_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p74_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_2_valid : leaf_adv320B1Span3p74_0_2.Valid model_adv320B1Span3p74_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p74_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_3_valid : leaf_adv320B1Span3p74_0_3.Valid model_adv320B1Span3p74_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p74_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_4_valid : leaf_adv320B1Span3p74_0_4.Valid model_adv320B1Span3p74_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p74_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_5_valid : leaf_adv320B1Span3p74_0_5.Valid model_adv320B1Span3p74_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p74_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_6_valid : leaf_adv320B1Span3p74_0_6.Valid model_adv320B1Span3p74_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p74_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_7_valid : leaf_adv320B1Span3p74_0_7.Valid model_adv320B1Span3p74_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p74_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_8_valid : leaf_adv320B1Span3p74_0_8.Valid model_adv320B1Span3p74_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p74_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_0_9_valid : leaf_adv320B1Span3p74_0_9.Valid model_adv320B1Span3p74_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p74_0_9 (by decide +kernel)

private theorem valid_adv320B1Span3p74_0 : tree_adv320B1Span3p74_0.Valid model_adv320B1Span3p74_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p74_0_0_valid,leaf_adv320B1Span3p74_0_1_valid⟩,leaf_adv320B1Span3p74_0_2_valid⟩,leaf_adv320B1Span3p74_0_3_valid⟩,leaf_adv320B1Span3p74_0_4_valid⟩,leaf_adv320B1Span3p74_0_5_valid⟩,leaf_adv320B1Span3p74_0_6_valid⟩,leaf_adv320B1Span3p74_0_7_valid⟩,leaf_adv320B1Span3p74_0_8_valid⟩,leaf_adv320B1Span3p74_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span3p74_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p74_0.orders model_adv320B1Span3p74_0.signs := by
    simpa only [model_adv320B1Span3p74_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p74_0.orders model_adv320B1Span3p74_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p74_0.orders model_adv320B1Span3p74_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p74_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p74_0_0_valid
    · exact cap_adv320B1Span3p74_0_1_valid
    · exact cap_adv320B1Span3p74_0_2_valid
    · exact cap_adv320B1Span3p74_0_3_valid
    · exact cap_adv320B1Span3p74_0_4_valid
    · exact cap_adv320B1Span3p74_0_5_valid
    · exact cap_adv320B1Span3p74_0_6_valid
    · exact cap_adv320B1Span3p74_0_7_valid
    · exact cap_adv320B1Span3p74_0_8_valid
    · exact cap_adv320B1Span3p74_0_9_valid
    · exact cap_adv320B1Span3p74_0_10_valid
    · exact cap_adv320B1Span3p74_0_11_valid
    · exact cap_adv320B1Span3p74_0_12_valid
    · exact cap_adv320B1Span3p74_0_13_valid
  have hExtra : model_adv320B1Span3p74_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p74_0.extra.bound := by
    simp only [model_adv320B1Span3p74_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p74_0.signs i (model_adv320B1Span3p74_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p74_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p74_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p74_0 valid_adv320B1Span3p74_0
private def model_adv320B1Span3p74_1 : ChartReplay 128 30 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 86075002473553520516991684340046045784713620756219226473475443188050382261754379601091445033045806869372921707337672350135485919896093350119246790744904656979452717388438935087999562019735119010327038765094635995097566578868934810295201446245393178325073231601800644295194145135966260570326001323823468345678131413596810197420810811870676476583908904574870922594646001273058789523274829604750383611526868015991404057519937453528977289649116098025395271669058491328736918663660324913947883024110654392403888927724322807752969311865426596187252553849845737394308836178482716411424590336796142391644808297048584735043996399310482661084343019437142600539798824002140221002202085885259632494332770723943209931867149404136930073866775664061867613127026762744585873742014938683544700 j.val
  caps := ![cap_adv320B1Span3p74_0_0,cap_adv320B1Span3p74_0_1,cap_adv320B1Span3p74_0_9,cap_adv320B1Span3p74_0_3,cap_adv320B1Span3p74_0_6,cap_adv320B1Span3p74_0_7,cap_adv320B1Span3p74_0_8]
  extra := asRow 0 0

private def leaf_adv320B1Span3p74_1_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3546406372098412263823720745942063876557962528619496551787975263451655576713394326276219902235088427227701626321787732923566654122090456618107981136798249080843445582420121957945446911555034295000830190226026756652492166169445302668589813726576770 (-31911206925646765119/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_1_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3507703992124202808078859700600293585461539634002571861392333254755788441835781213602021999233066914348173626763176813850887002409161006838812979830763470846571685788125340493115747256576283844479428964853117122441229037582243280678806320064864384 (-404005836424168137/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_1_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3364195845048497966007423431935503006527682495757738850319407317557999365642986865884389576464695881485268584066674897134944117988139919861677686950954044570935990476063506711320323123395431339316013797389183585787884325709220934550399513351254146 (-193738515991902950721/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_1_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3195398628109743340679797008381038956199646105579829189995961379854541141655828445279411563894270754580294183574684369037618759522825470538251812742588916535012622687957679624703821587153245039196142526512347712932858178525338204001500396379967616 (-920088831637811867799/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_1_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3048228725280064281535290379616035948456063172509469545644858018379797157721079670983854694923851651377332001459068068238986930064392327757817837751624395368446311666985507747404513482132805029915470000720776370435611969937252779085747979495723138 (-1755424968667633203/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_1_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3411733370193205117213831838729949016496048643454155214175572191666827473451253637356204823405484093610521191263169276760841887005106183994683975186255870174115089098872591117537279900745001704204404604825799805750382044168739949432461852519620736 (-1964761281053504247/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p74_1_6 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3308982132944978620630045051363489500644571395123925358073131199456011834931328245915154390859871615380905455523389855482541711530575177140698919032964557451720057436674086174218276405125258769066525781697307949959285164704250989444614088064327808 (-1905588503596155591/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p74_1 : ChartTree 30 7 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv320B1Span3p74_1_0)
              (.leaf leaf_adv320B1Span3p74_1_1))
            (.leaf leaf_adv320B1Span3p74_1_2))
          (.leaf leaf_adv320B1Span3p74_1_3))
        (.leaf leaf_adv320B1Span3p74_1_4))
      (.leaf leaf_adv320B1Span3p74_1_5))
    (.leaf leaf_adv320B1Span3p74_1_6)

private theorem support_adv320B1Span3p74_1 : ∀ j, ((model_adv320B1Span3p74_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p74_1_0_valid : leaf_adv320B1Span3p74_1_0.Valid model_adv320B1Span3p74_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p74_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_1_1_valid : leaf_adv320B1Span3p74_1_1.Valid model_adv320B1Span3p74_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p74_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_1_2_valid : leaf_adv320B1Span3p74_1_2.Valid model_adv320B1Span3p74_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p74_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_1_3_valid : leaf_adv320B1Span3p74_1_3.Valid model_adv320B1Span3p74_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p74_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_1_4_valid : leaf_adv320B1Span3p74_1_4.Valid model_adv320B1Span3p74_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p74_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_1_5_valid : leaf_adv320B1Span3p74_1_5.Valid model_adv320B1Span3p74_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p74_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p74_1_6_valid : leaf_adv320B1Span3p74_1_6.Valid model_adv320B1Span3p74_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p74_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p74_1_6 (by decide +kernel)

private theorem valid_adv320B1Span3p74_1 : tree_adv320B1Span3p74_1.Valid model_adv320B1Span3p74_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p74_1_0_valid,leaf_adv320B1Span3p74_1_1_valid⟩,leaf_adv320B1Span3p74_1_2_valid⟩,leaf_adv320B1Span3p74_1_3_valid⟩,leaf_adv320B1Span3p74_1_4_valid⟩,leaf_adv320B1Span3p74_1_5_valid⟩,leaf_adv320B1Span3p74_1_6_valid⟩

theorem middlePrimal_replay_adv320B1Span3p74_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p74_1.orders model_adv320B1Span3p74_1.signs := by
    simpa only [model_adv320B1Span3p74_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p74_1.orders model_adv320B1Span3p74_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p74_1.orders model_adv320B1Span3p74_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p74_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p74_0_0_valid
    · exact cap_adv320B1Span3p74_0_1_valid
    · exact cap_adv320B1Span3p74_0_9_valid
    · exact cap_adv320B1Span3p74_0_3_valid
    · exact cap_adv320B1Span3p74_0_6_valid
    · exact cap_adv320B1Span3p74_0_7_valid
    · exact cap_adv320B1Span3p74_0_8_valid
  have hExtra : model_adv320B1Span3p74_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p74_1.extra.bound := by
    simp only [model_adv320B1Span3p74_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p74_1.signs i (model_adv320B1Span3p74_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p74_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p74_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p74_1 valid_adv320B1Span3p74_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p74_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p74_1 p ha hb X h

#print axioms solution
