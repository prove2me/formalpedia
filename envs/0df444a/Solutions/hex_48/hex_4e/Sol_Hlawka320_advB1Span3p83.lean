-- Prove2me | solution 1 for Hlawka320.advB1Span3p83
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:03:37.305279+00:00
-- url     : https://prove2.me/submissions/6b72d83a-8e60-46ba-ba60-6e5081d39a75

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
private def cap_adv320B1Span3p83_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_0_valid : cap_adv320B1Span3p83_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_1_valid : cap_adv320B1Span3p83_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_2_valid : cap_adv320B1Span3p83_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_3_valid : cap_adv320B1Span3p83_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_4_valid : cap_adv320B1Span3p83_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_5_valid : cap_adv320B1Span3p83_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_6_valid : cap_adv320B1Span3p83_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_7_valid : cap_adv320B1Span3p83_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_8_valid : cap_adv320B1Span3p83_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_9_valid : cap_adv320B1Span3p83_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_10_valid : cap_adv320B1Span3p83_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_11_valid : cap_adv320B1Span3p83_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_12_valid : cap_adv320B1Span3p83_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_13_valid : cap_adv320B1Span3p83_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_14_valid : cap_adv320B1Span3p83_0_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_14) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p83_0_15 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p83_0_15_valid : cap_adv320B1Span3p83_0_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p83_0_15) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p83_0 : ChartReplay 128 58 16 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 21081234606130540225293759039211636252315483213188219116063510650799967700546046890305965253169231577832183396891833926382197771062158819486779314451636119468270693522797642505442655571931106392983030177760516136385437602390557077581300135557269628469404630472132481857095288642259107648661108847429242896950905048775669199191950475085480504639273484217094377783214117554486815470153637694980449243755312984464524144879282094721615516286787780895988750774393833578167945735307414931816557411323542669228479933648639663870110597835644863693769912698436622796471719669420132235531319292039716120836582479762882651520766768265664431196851504652017718106725137099324826027235450264846982118920978350127283019360272633677270660120212093831814624859084105193525789791950444352156586831630284533117859031317547222993258114581844489149853329919187283921949696489780070212093435920466723892241910454740380638631836325961551410670592531531218133061431932063573532822191974903014877698930712865719606353914575326581968263054953957293418407149725951696954079610893238162665345140978782174872598814263931225252561762837677171285508016000674864362021576272081736550703647799889059281540777826066615801360118468528538205283380873964387775825876687796195851526441621647742673620448414793972474012569828974477817132635443040851992795000492319015733460211735149313075329397111384249787779739111806648113742487158586987652934107069366621408793051490569297174342029366632679592645088786510168867034441274570698295069366317 j.val
  caps := ![cap_adv320B1Span3p83_0_0,cap_adv320B1Span3p83_0_1,cap_adv320B1Span3p83_0_2,cap_adv320B1Span3p83_0_3,cap_adv320B1Span3p83_0_4,cap_adv320B1Span3p83_0_5,cap_adv320B1Span3p83_0_6,cap_adv320B1Span3p83_0_7,cap_adv320B1Span3p83_0_8,cap_adv320B1Span3p83_0_9,cap_adv320B1Span3p83_0_10,cap_adv320B1Span3p83_0_11,cap_adv320B1Span3p83_0_12,cap_adv320B1Span3p83_0_13,cap_adv320B1Span3p83_0_14,cap_adv320B1Span3p83_0_15]
  extra := asRow 0 0

private def leaf_adv320B1Span3p83_0_0 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3546995996484025857461561955596657779986504000074654951167405373579293345896602958260582985067622998722752303877242594905016828174124589893670536120014536188042946044096811505506687373519447098670459172815853093099536942810026688731652937812562050 (-2042656816025326008999/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_1 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3534904802562704426183910568066070950957767463398795053890577801038801654257297474221935686601746802072793230051410060854940212574702019823275254523640381970112003011883807239234732793949904644529842060121421373273218370062587137717996094741545090 (-40713873783334540347/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_2 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3541934270262322876418699068115751884373071699674652355787442626008825583012608519107734564745326526311741377959854592284967621478294492963702712850792881177330873627932780820481098620932306280208785671815633306586250413303340709695466295193038978 (-2039741862515208201/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_3 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3441949842252838980393344218552325949004586594224789344833525835063864505868007179262988224185792048264210583208951891307607569330617925231023422249777198496747384269399973993956883136258949581275394919117380194995251113643169782337835218710614146 (-99108120625108269/25000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_4 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3467769878812038298100735211926023658475154758962397943558132339103328363476861641842353517142299977498964030386209605134975561304536305478878485428511081670391540132810356759219888650849159562228763136295188830478858517922942463502925993223860354 (-99851590126067829/25000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_5 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3522155038028411193729777708879598923910304054386302127021754181426996004610964580655947414984831284597336131634554247799957829197856958071217928799120101635563533788464201304078607904849465090132969458220175117424110635094217291211853602473001088 (-2028351314938547433/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_6 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3494783177391547107897314810293067417094602596358940904808921953561129623241352984574577835939265955302230916966159457819026823344408709069663670341461513109230368317266760789811512529388154824066029006696790623141650512163490462458757749235748992 (-503147071610617083/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_7 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3179585614210688371688678030109437675345249861056054544491493486042566209343565525726964395766431877163327985524202174992205110919147194543022271613896322956663660945645986828791376781536388151644373617128582124721524086039396985330230417179046016 (-183107119042305399669/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_8 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3056136703881214546893827362583006089755862671349758826397807063932341276509139461795909362066977751795552401101423217197154535808154093747585424065625019475982716608098767226579250018793295264141997894238834797975901150088803507345003804132499586 (-1759978979395652829/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_9 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3346989971493981204267811095652655541536178178545477672177484032251690831580195781031540430338359675237563399635373938702417258329529138040379764297209435898303116162542150721093296262674589307794728209153097325312968993845538431167250407897149570 (-481869156697726389/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_10 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3466611467585913823786204440684224983678432477241091030530501358761573209280672641186789316159024263476290291673886101210889552960465100510496936598226225070525847556193761100827922781943927768118579979529618872256198970099277314952239961893240962 (-1996364663716722747/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_11 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3494663569882657153928047353541439799817569712066689049923750681493065160601384097821847995991970882137864215167435586484454114407370343314716840529595128725590138672581503246296063745420510923365756296875738536600875539107792331171770577589964930 (-62891231269709105103/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p83_0_12 : ReplayLeaf 58 16 := (decodeReplayLeaf 16 3463817856054782751925341474217850197214388580539184688655335288626605474850742936573099163469646389139002501264332681595269918730808271495249835666732644386666342004917200345739047780350453991950889067650601714492352131212718576973516904048955522 (-997377939533728053/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p83_0 : ChartTree 58 16 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 2 false
                  (.split 1 false
                    (.split 1 true
                      (.split 2 false
                        (.split 2 true
                          (.leaf leaf_adv320B1Span3p83_0_0)
                          (.leaf leaf_adv320B1Span3p83_0_1))
                        (.leaf leaf_adv320B1Span3p83_0_2))
                      (.leaf leaf_adv320B1Span3p83_0_3))
                    (.leaf leaf_adv320B1Span3p83_0_4))
                  (.leaf leaf_adv320B1Span3p83_0_5))
                (.leaf leaf_adv320B1Span3p83_0_6))
              (.leaf leaf_adv320B1Span3p83_0_7))
            (.leaf leaf_adv320B1Span3p83_0_8))
          (.leaf leaf_adv320B1Span3p83_0_9))
        (.leaf leaf_adv320B1Span3p83_0_10))
      (.leaf leaf_adv320B1Span3p83_0_11))
    (.leaf leaf_adv320B1Span3p83_0_12)

private theorem support_adv320B1Span3p83_0 : ∀ j, ((model_adv320B1Span3p83_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p83_0_0_valid : leaf_adv320B1Span3p83_0_0.Valid model_adv320B1Span3p83_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p83_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_1_valid : leaf_adv320B1Span3p83_0_1.Valid model_adv320B1Span3p83_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p83_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_2_valid : leaf_adv320B1Span3p83_0_2.Valid model_adv320B1Span3p83_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p83_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_3_valid : leaf_adv320B1Span3p83_0_3.Valid model_adv320B1Span3p83_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p83_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_4_valid : leaf_adv320B1Span3p83_0_4.Valid model_adv320B1Span3p83_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p83_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_5_valid : leaf_adv320B1Span3p83_0_5.Valid model_adv320B1Span3p83_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p83_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_6_valid : leaf_adv320B1Span3p83_0_6.Valid model_adv320B1Span3p83_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span3p83_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_7_valid : leaf_adv320B1Span3p83_0_7.Valid model_adv320B1Span3p83_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p83_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_8_valid : leaf_adv320B1Span3p83_0_8.Valid model_adv320B1Span3p83_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p83_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_9_valid : leaf_adv320B1Span3p83_0_9.Valid model_adv320B1Span3p83_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p83_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_10_valid : leaf_adv320B1Span3p83_0_10.Valid model_adv320B1Span3p83_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p83_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_11_valid : leaf_adv320B1Span3p83_0_11.Valid model_adv320B1Span3p83_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p83_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p83_0_12_valid : leaf_adv320B1Span3p83_0_12.Valid model_adv320B1Span3p83_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p83_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p83_0_12 (by decide +kernel)

private theorem valid_adv320B1Span3p83_0 : tree_adv320B1Span3p83_0.Valid model_adv320B1Span3p83_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p83_0_0_valid,leaf_adv320B1Span3p83_0_1_valid⟩,leaf_adv320B1Span3p83_0_2_valid⟩,leaf_adv320B1Span3p83_0_3_valid⟩,leaf_adv320B1Span3p83_0_4_valid⟩,leaf_adv320B1Span3p83_0_5_valid⟩,leaf_adv320B1Span3p83_0_6_valid⟩,leaf_adv320B1Span3p83_0_7_valid⟩,leaf_adv320B1Span3p83_0_8_valid⟩,leaf_adv320B1Span3p83_0_9_valid⟩,leaf_adv320B1Span3p83_0_10_valid⟩,leaf_adv320B1Span3p83_0_11_valid⟩,leaf_adv320B1Span3p83_0_12_valid⟩

theorem middlePrimal_replay_adv320B1Span3p83_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p83_0.orders model_adv320B1Span3p83_0.signs := by
    simpa only [model_adv320B1Span3p83_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p83_0.orders model_adv320B1Span3p83_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p83_0.orders model_adv320B1Span3p83_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p83_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p83_0_0_valid
    · exact cap_adv320B1Span3p83_0_1_valid
    · exact cap_adv320B1Span3p83_0_2_valid
    · exact cap_adv320B1Span3p83_0_3_valid
    · exact cap_adv320B1Span3p83_0_4_valid
    · exact cap_adv320B1Span3p83_0_5_valid
    · exact cap_adv320B1Span3p83_0_6_valid
    · exact cap_adv320B1Span3p83_0_7_valid
    · exact cap_adv320B1Span3p83_0_8_valid
    · exact cap_adv320B1Span3p83_0_9_valid
    · exact cap_adv320B1Span3p83_0_10_valid
    · exact cap_adv320B1Span3p83_0_11_valid
    · exact cap_adv320B1Span3p83_0_12_valid
    · exact cap_adv320B1Span3p83_0_13_valid
    · exact cap_adv320B1Span3p83_0_14_valid
    · exact cap_adv320B1Span3p83_0_15_valid
  have hExtra : model_adv320B1Span3p83_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p83_0.extra.bound := by
    simp only [model_adv320B1Span3p83_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p83_0.signs i (model_adv320B1Span3p83_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p83_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p83_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p83_0 valid_adv320B1Span3p83_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p83_0 p ha hb X h

#print axioms solution
