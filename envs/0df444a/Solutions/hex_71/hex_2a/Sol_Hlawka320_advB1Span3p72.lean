-- Prove2me | solution 1 for Hlawka320.advB1Span3p72
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:40:53.432046+00:00
-- url     : https://prove2.me/submissions/97085afc-a844-47df-99a0-e4615a6599ff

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
private def cap_adv320B1Span3p72_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_0_valid : cap_adv320B1Span3p72_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_1_valid : cap_adv320B1Span3p72_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_2_valid : cap_adv320B1Span3p72_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_3_valid : cap_adv320B1Span3p72_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_4_valid : cap_adv320B1Span3p72_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_5_valid : cap_adv320B1Span3p72_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_6_valid : cap_adv320B1Span3p72_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_7_valid : cap_adv320B1Span3p72_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_8_valid : cap_adv320B1Span3p72_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_9_valid : cap_adv320B1Span3p72_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_0_10_valid : cap_adv320B1Span3p72_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p72_0 : ChartReplay 128 56 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3076524626495663968963005150478413052959712174032137568634650324198440931722664814340265030151236578570686307368133535424772682191758470752294303979001813184466873673977734480465287283364110545746230251967288191574745941256192848935433343055342456345320813935948015123371586416158484421976583412063264059952873771540967598345662815705927063823229388109755751528932206693882533827396531775757972032656073377155811626695414302374003362817280472034345412001219662944037996396166985877332336639885270014919556662980540516520225239468068805828205717918993386887740814115274065340366473529240633236211961948170574722969814634137384249703910834247543820197763619818667753458181228297131022425874832103019771152287150849960513277912601484473677212670875800533195644724766925391200908520611770177312663259254931519552636492856340680241264595404727966388457357156699663502507934398133190197507490277915513568661349148471304098195763310239739222798790649224663561810101925452189640542657055629179598389020324193158656896561768641806862666787566916454771791963793965904825682193677744678682127202097962223983688837570082835725840486743761353941409388555522248105341212622317165793576620430178034822089249089331512494277204532445421509903371102942652353937401493294636307529147000008468747113253325815470163766387602284786820211141142419703217242080065729480506637519799875760727749590381343770931523981037679820531473607327558239006761734064295063931607099483536 j.val
  caps := ![cap_adv320B1Span3p72_0_0,cap_adv320B1Span3p72_0_1,cap_adv320B1Span3p72_0_2,cap_adv320B1Span3p72_0_3,cap_adv320B1Span3p72_0_4,cap_adv320B1Span3p72_0_5,cap_adv320B1Span3p72_0_6,cap_adv320B1Span3p72_0_7,cap_adv320B1Span3p72_0_8,cap_adv320B1Span3p72_0_9,cap_adv320B1Span3p72_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span3p72_0_0 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3547089088216772779535905147079964334410171159829168002324189582364946056603102132977794880060165154787536846719471104979582603769954746477965344144805824590531433818543215397305929374259193628409169974622090019152830805272316191444687702837379200 (-408542080595198655909/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_1 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3535753072976906195970508487504061513247569608674763706521159169884008355961203165426422282961150950326595504673459886926596963057432321601192288092834112140733417630540205053354674645764152686702502547719579051084573821743673201718247739159838848 (-407236435037149615161/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_2 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3541548306833157507920716322354299670279484564483681628290887558645550674296718710779454911957176505356895396906654351132116850070484780278848395427729291340073845470056554748303363730853427205763851284680783652634720849541088588632996938417135744 (-1019759787586118559/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_3 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3424430572019976821470097191325778900443460399266916782182689992538191775838716188910459532537151356893499004387040756802137362695672525727129795813567182403258869407001675858153426499902173010448733789957124301166207199416370885004436519710216322 (-197207338694853273/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_4 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3453416404712774422889777440689134239369378485637267177393410871634176253572625875666890375410317190023089660762850184172268748268775901399070105048572271632549928509617232742067039475790414969564709420381030729616917534224317684760448012750725248 (-994382912266776062247/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_5 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3477317016851765741184917399529430761374291365292804980648548752200968598628237851055581439825390795784366345789993552913282300041305208926828054924096379253005816362132074256567956862456682454024897175968469799054737107391776838470917361904423042 (-500632452688804461/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_6 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3523380415915109523166453830995106750130109206870573959775473954771949380345350547402723788781551673128586291103958717457887282310864899964149266379043440339277373465051047211228859018124621127778035692496053807350288862668551801542708738122031232 (-2029056960897653721/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_7 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3151516893971726426895847091001736415155851845214208078817891496634425480504155460232391427376641342652009885350217599567680003395229049483820534468150057860641835170617106997735845484762694064973266154391828514989490570352510295177681898477682946 (-362981374130299423071/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_8 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 2970996474158164289207584652140193436551677372857554221392569496780395598740346642499353331053219465315031228196957281359549163946580969423380734981460315648558134082839852029104012552567503026690320322504634390123041300061263103613712408454070530 (-8554740605963757/2500000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_9 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3270405221039218588390419606848376005630049554807382642992344478022646694867456980120305198258633568638597741387494589555530786332547217783775986308085207126333226800857542835938847713640627854445060300424252533464586964485886906041318933989597314 (-941686341919916181/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_10 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3370025096197129714045570248599635357040757284572196052290038833622430884112697296762528063101061876631050704274991414461525618584198323691190932256093592864290905376629280104552764199294144543502977286049643328644651265301341385412806173750423680 (-1940742153943533447/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_11 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3452207123829667809111821475506062577777933190735052210956463971319122255256081590091006174096066041230035543088844254422598008735853613137535089627227481701712129577050067732949035425546431748861517148149621299529520130667428171057752364174508164 (-1988069433317550309/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_0_12 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3461311828693000150155624671251709513954004868766452262871771233245117367578103785996174751354494796752585136164896155395566905842448361696350376672174894580992108405552766892315392875344570207837114580841731365611814055303816554997416796301066374 (-1993312658956070397/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p72_0 : ChartTree 56 11 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.split 1 true
                  (.split 0 false
                    (.split 0 true
                      (.split 1 false
                        (.split 1 true
                          (.leaf leaf_adv320B1Span3p72_0_0)
                          (.leaf leaf_adv320B1Span3p72_0_1))
                        (.leaf leaf_adv320B1Span3p72_0_2))
                      (.leaf leaf_adv320B1Span3p72_0_3))
                    (.leaf leaf_adv320B1Span3p72_0_4))
                  (.leaf leaf_adv320B1Span3p72_0_5))
                (.leaf leaf_adv320B1Span3p72_0_6))
              (.leaf leaf_adv320B1Span3p72_0_7))
            (.leaf leaf_adv320B1Span3p72_0_8))
          (.leaf leaf_adv320B1Span3p72_0_9))
        (.leaf leaf_adv320B1Span3p72_0_10))
      (.leaf leaf_adv320B1Span3p72_0_11))
    (.leaf leaf_adv320B1Span3p72_0_12)

private theorem support_adv320B1Span3p72_0 : ∀ j, ((model_adv320B1Span3p72_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p72_0_0_valid : leaf_adv320B1Span3p72_0_0.Valid model_adv320B1Span3p72_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv320B1Span3p72_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_1_valid : leaf_adv320B1Span3p72_0_1.Valid model_adv320B1Span3p72_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p72_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_2_valid : leaf_adv320B1Span3p72_0_2.Valid model_adv320B1Span3p72_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p72_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_3_valid : leaf_adv320B1Span3p72_0_3.Valid model_adv320B1Span3p72_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p72_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_4_valid : leaf_adv320B1Span3p72_0_4.Valid model_adv320B1Span3p72_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p72_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_5_valid : leaf_adv320B1Span3p72_0_5.Valid model_adv320B1Span3p72_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p72_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_6_valid : leaf_adv320B1Span3p72_0_6.Valid model_adv320B1Span3p72_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p72_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_7_valid : leaf_adv320B1Span3p72_0_7.Valid model_adv320B1Span3p72_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p72_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_8_valid : leaf_adv320B1Span3p72_0_8.Valid model_adv320B1Span3p72_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p72_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_9_valid : leaf_adv320B1Span3p72_0_9.Valid model_adv320B1Span3p72_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p72_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_10_valid : leaf_adv320B1Span3p72_0_10.Valid model_adv320B1Span3p72_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p72_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_11_valid : leaf_adv320B1Span3p72_0_11.Valid model_adv320B1Span3p72_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p72_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_0_12_valid : leaf_adv320B1Span3p72_0_12.Valid model_adv320B1Span3p72_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p72_0_12 (by decide +kernel)

private theorem valid_adv320B1Span3p72_0 : tree_adv320B1Span3p72_0.Valid model_adv320B1Span3p72_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p72_0_0_valid,leaf_adv320B1Span3p72_0_1_valid⟩,leaf_adv320B1Span3p72_0_2_valid⟩,leaf_adv320B1Span3p72_0_3_valid⟩,leaf_adv320B1Span3p72_0_4_valid⟩,leaf_adv320B1Span3p72_0_5_valid⟩,leaf_adv320B1Span3p72_0_6_valid⟩,leaf_adv320B1Span3p72_0_7_valid⟩,leaf_adv320B1Span3p72_0_8_valid⟩,leaf_adv320B1Span3p72_0_9_valid⟩,leaf_adv320B1Span3p72_0_10_valid⟩,leaf_adv320B1Span3p72_0_11_valid⟩,leaf_adv320B1Span3p72_0_12_valid⟩

theorem middlePrimal_replay_adv320B1Span3p72_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p72_0.orders model_adv320B1Span3p72_0.signs := by
    simpa only [model_adv320B1Span3p72_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p72_0.orders model_adv320B1Span3p72_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p72_0.orders model_adv320B1Span3p72_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p72_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p72_0_0_valid
    · exact cap_adv320B1Span3p72_0_1_valid
    · exact cap_adv320B1Span3p72_0_2_valid
    · exact cap_adv320B1Span3p72_0_3_valid
    · exact cap_adv320B1Span3p72_0_4_valid
    · exact cap_adv320B1Span3p72_0_5_valid
    · exact cap_adv320B1Span3p72_0_6_valid
    · exact cap_adv320B1Span3p72_0_7_valid
    · exact cap_adv320B1Span3p72_0_8_valid
    · exact cap_adv320B1Span3p72_0_9_valid
    · exact cap_adv320B1Span3p72_0_10_valid
  have hExtra : model_adv320B1Span3p72_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p72_0.extra.bound := by
    simp only [model_adv320B1Span3p72_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p72_0.signs i (model_adv320B1Span3p72_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p72_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p72_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p72_0 valid_adv320B1Span3p72_0
private def cap_adv320B1Span3p72_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_2_valid : cap_adv320B1Span3p72_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_4_valid : cap_adv320B1Span3p72_1_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_5_valid : cap_adv320B1Span3p72_1_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_7_valid : cap_adv320B1Span3p72_1_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_10 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_10_valid : cap_adv320B1Span3p72_1_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_10) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_11_valid : cap_adv320B1Span3p72_1_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_12_valid : cap_adv320B1Span3p72_1_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_14_valid : cap_adv320B1Span3p72_1_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_14) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_1_16 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_1_16_valid : cap_adv320B1Span3p72_1_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_1_16) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p72_1 : ChartReplay 128 69 17 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 12191468200919882572045324279846431331534456040130155248053191527244628293186756448484140965375044344196103221636239313462057346017737820430445526652435937557981073157026601743838292761891696357432505370383645845345183709525836560375823869459564220928659039813861768464907025434833255504211563031755877503319548762952967096146402218627641423554105013529714531561899788153989080417038811701578450020439063356489443416302326270481694300096464937396000819885895016980133653204111416604551188669466489484847710227481453899778009413039994587417010096197017438243841223235550863744790629697189136660563675304986025237988074264786985661255724436710800709224995996383315494873837650023724481897476133193818031774475585658248481982002988610816653789649064437877245427196337477052323380624922241598003184637391286205396310950870284198088409223648976552294390279739290924950060025523064183078969482598671089224960548186283902347212263282852477752344433479333837164097458674489031983902817288767462900649907577808299317898929495209604384609725469964181008746181612307892840339039828002670009364132579301854776889745417842211992119110658864928350496814684701415251084644711402654496209305279862734916862057714266963179896477264390362658726459458479242667120323866856492097128088338002021593874978851929361628808441957513864022057685218418534666981349389447261670749464016532537720052038103194141647516121333297690178976301492149729131051699017549657572678733818523062943618111350358790004093731555911420742079469270895897378720870302662535525577627584585333062281692280431605213007087967542248002659931616267362685238526886344074729405439774544591797661194584142088985347831091833229128274723570186451825810596884447382430904158018894788589777175258948048991300804879628905974647263225420303290864451 j.val
  caps := ![cap_adv320B1Span3p72_0_0,cap_adv320B1Span3p72_0_1,cap_adv320B1Span3p72_1_2,cap_adv320B1Span3p72_0_4,cap_adv320B1Span3p72_1_4,cap_adv320B1Span3p72_1_5,cap_adv320B1Span3p72_0_5,cap_adv320B1Span3p72_1_7,cap_adv320B1Span3p72_0_6,cap_adv320B1Span3p72_0_2,cap_adv320B1Span3p72_1_10,cap_adv320B1Span3p72_1_11,cap_adv320B1Span3p72_1_12,cap_adv320B1Span3p72_0_9,cap_adv320B1Span3p72_1_14,cap_adv320B1Span3p72_0_10,cap_adv320B1Span3p72_1_16]
  extra := asRow 0 0

private def leaf_adv320B1Span3p72_1_0 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3547536913107962116101876856906398669139340627801723738926577506972732277924431259500697191907355439198502530120274741660420511003604355521872616211007015275701498857628316650716239378187258210162354049499925447703779096698198979871098500782121088 (-2042968306826583297/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_1 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3517479900362226911451857955690984153140327148319022800261867406974068110893906476240945257899391976661450212297396977441177973075713091112326155768941577984117747715702123936591155912267485959777127674767992957089959035682706048178445808482214016 (-253207372171787169/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_2 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3542717214972627699386837363502906219856545287421433099347194480617143734142275954776416179018688717849922933954172116121908714907901728580532095613142008218406524007902934815403847658056643509594414479500563484354101391133798482718209243073876096 (-51004817267697015357/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_3 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3538758498154006799919344797598678484157779566258670242545917935754436685964897717269148227655721307958949346885331281508795902877689775510562431689766458099381988025932826832753894254273440180313997731956789941993781285534150872974205687097151616 (-2037912953377633929/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_4 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3423940629240749011783130371044351428536629798228838863511597996373025818806818710191453716128474011813212839421309085722413772879024284896531601917071961419523172809063386261470921517860201606645724624168226782698920265092881578625711451019591810 (-197179125927815871909/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_5 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3418069025781696417445474388241797717020596625227533253827557832366835021168961594704594617687636352209221837234926980817566263420765068822019442013644281733740089137806857092138417165329753608590700459125498892461094845019350720899613762012332162 (-984204933417482589/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_6 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3454032570921462961000508843590052428187555611195335616280319238979886567456610282175602594307996175169732375340773423327692163146290512796324817688978551483502516723100459583718010678574167447634523127852753565771158998687300370263384694432432256 (-19891207289653587/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_7 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3521576952433397487613210133762839920827616442522343223862024934184740027885588984873963768511454875213408552733611063569584821306514020480575010331970972105004514875100726979725152811117030419359555159076845809386697281782842477459367010409025664 (-1014009206954343363/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_8 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3451979916447253256937157566489549673747278227247976962448006301255763666748537649153186438500011928611697234400414620603247371841869637218679204447541130201828577815340000235179589228477771745204668200364806805352774511830099542669738868390027392 (-1987938607928045979/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_9 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3509256441328220563515760302816183755850979954130655512897045924196382660505059805649188133392059449971264000665576317499917278343418308274139291033698176322860187302829247493198350972500221374512831724005520458252411830238908652633101823893110912 (-2020923191524635921/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_10 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3278649882275366708326503849960033319358472208640327132136002523109845612777495227864541161888975866532020689013289382477148402642820441454913235593507515086447685562052316035562996404143199422029975244522362295611263703864550240551091039766438018 (-1888120728016846329/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_11 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3250964729147883473315037656680996959033098184849181979120195348915101601353511619729450875135170026750120622508963696605460443710878714255016866200962517033487594754372494959895976489298823317472709974923788877308707950046403932107533478940774528 (-234022157390156829/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_12 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3374599432238879335941109162900356502355895635221730732660666967763867544773074312455244721574464788213894312273349385339167045263334547617299187378292122772187787931139224131713534780917980300190889525758981208070137813218884858059024333506728064 (-1943376494126623953/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_13 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3386253193994631326690712214811619871009372037705774490218345095523483436946308990511022121824138849955297843791534556213332461664370730651227131785302458947329361212639509547549269298545284701757281028315160234617262796557060512229638043460780166 (-1950087625186724547/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_14 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3432297292281823625210315100787293654508662759204757293214812005809045560688312962071140962270377162441747440922860351562030296986459605293205120068540320480831098705751110658553372673447839236644579918402352354049842252990135317500400831345692800 (-7906414767933693/2000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_1_15 : ReplayLeaf 69 17 := (decodeReplayLeaf 16 3536893824383556540855913211540943351139413636815775897245286689851000918803148709806183848401627493760627925850905524022326157161217646765770223086341149743308690885108950605454008631013050338688761926480041137425764220682822401402312548605800580 (-2036839131980303697/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p72_1 : ChartTree 69 17 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 0 true
                          (.split 1 true
                            (.split 1 false
                              (.split 2 false
                                (.leaf leaf_adv320B1Span3p72_1_0)
                                (.leaf leaf_adv320B1Span3p72_1_1))
                              (.leaf leaf_adv320B1Span3p72_1_2))
                            (.leaf leaf_adv320B1Span3p72_1_3))
                          (.leaf leaf_adv320B1Span3p72_1_4))
                        (.leaf leaf_adv320B1Span3p72_1_5))
                      (.leaf leaf_adv320B1Span3p72_1_6))
                    (.leaf leaf_adv320B1Span3p72_1_7))
                  (.leaf leaf_adv320B1Span3p72_1_8))
                (.leaf leaf_adv320B1Span3p72_1_9))
              (.leaf leaf_adv320B1Span3p72_1_10))
            (.leaf leaf_adv320B1Span3p72_1_11))
          (.leaf leaf_adv320B1Span3p72_1_12))
        (.leaf leaf_adv320B1Span3p72_1_13))
      (.leaf leaf_adv320B1Span3p72_1_14))
    (.leaf leaf_adv320B1Span3p72_1_15)

private theorem support_adv320B1Span3p72_1 : ∀ j, ((model_adv320B1Span3p72_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p72_1_0_valid : leaf_adv320B1Span3p72_1_0.Valid model_adv320B1Span3p72_1 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span3p72_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_1_valid : leaf_adv320B1Span3p72_1_1.Valid model_adv320B1Span3p72_1 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p72_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_2_valid : leaf_adv320B1Span3p72_1_2.Valid model_adv320B1Span3p72_1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p72_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_3_valid : leaf_adv320B1Span3p72_1_3.Valid model_adv320B1Span3p72_1 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p72_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_4_valid : leaf_adv320B1Span3p72_1_4.Valid model_adv320B1Span3p72_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p72_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_5_valid : leaf_adv320B1Span3p72_1_5.Valid model_adv320B1Span3p72_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span3p72_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_6_valid : leaf_adv320B1Span3p72_1_6.Valid model_adv320B1Span3p72_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p72_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_7_valid : leaf_adv320B1Span3p72_1_7.Valid model_adv320B1Span3p72_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p72_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_8_valid : leaf_adv320B1Span3p72_1_8.Valid model_adv320B1Span3p72_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p72_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_9_valid : leaf_adv320B1Span3p72_1_9.Valid model_adv320B1Span3p72_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p72_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_10_valid : leaf_adv320B1Span3p72_1_10.Valid model_adv320B1Span3p72_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p72_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_11_valid : leaf_adv320B1Span3p72_1_11.Valid model_adv320B1Span3p72_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span3p72_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_12_valid : leaf_adv320B1Span3p72_1_12.Valid model_adv320B1Span3p72_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p72_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_13_valid : leaf_adv320B1Span3p72_1_13.Valid model_adv320B1Span3p72_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p72_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_14_valid : leaf_adv320B1Span3p72_1_14.Valid model_adv320B1Span3p72_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p72_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_1_15_valid : leaf_adv320B1Span3p72_1_15.Valid model_adv320B1Span3p72_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv320B1Span3p72_1_15 (by decide +kernel)

private theorem valid_adv320B1Span3p72_1 : tree_adv320B1Span3p72_1.Valid model_adv320B1Span3p72_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p72_1_0_valid,leaf_adv320B1Span3p72_1_1_valid⟩,leaf_adv320B1Span3p72_1_2_valid⟩,leaf_adv320B1Span3p72_1_3_valid⟩,leaf_adv320B1Span3p72_1_4_valid⟩,leaf_adv320B1Span3p72_1_5_valid⟩,leaf_adv320B1Span3p72_1_6_valid⟩,leaf_adv320B1Span3p72_1_7_valid⟩,leaf_adv320B1Span3p72_1_8_valid⟩,leaf_adv320B1Span3p72_1_9_valid⟩,leaf_adv320B1Span3p72_1_10_valid⟩,leaf_adv320B1Span3p72_1_11_valid⟩,leaf_adv320B1Span3p72_1_12_valid⟩,leaf_adv320B1Span3p72_1_13_valid⟩,leaf_adv320B1Span3p72_1_14_valid⟩,leaf_adv320B1Span3p72_1_15_valid⟩

theorem middlePrimal_replay_adv320B1Span3p72_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p72_1.orders model_adv320B1Span3p72_1.signs := by
    simpa only [model_adv320B1Span3p72_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p72_1.orders model_adv320B1Span3p72_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p72_1.orders model_adv320B1Span3p72_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p72_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p72_0_0_valid
    · exact cap_adv320B1Span3p72_0_1_valid
    · exact cap_adv320B1Span3p72_1_2_valid
    · exact cap_adv320B1Span3p72_0_4_valid
    · exact cap_adv320B1Span3p72_1_4_valid
    · exact cap_adv320B1Span3p72_1_5_valid
    · exact cap_adv320B1Span3p72_0_5_valid
    · exact cap_adv320B1Span3p72_1_7_valid
    · exact cap_adv320B1Span3p72_0_6_valid
    · exact cap_adv320B1Span3p72_0_2_valid
    · exact cap_adv320B1Span3p72_1_10_valid
    · exact cap_adv320B1Span3p72_1_11_valid
    · exact cap_adv320B1Span3p72_1_12_valid
    · exact cap_adv320B1Span3p72_0_9_valid
    · exact cap_adv320B1Span3p72_1_14_valid
    · exact cap_adv320B1Span3p72_0_10_valid
    · exact cap_adv320B1Span3p72_1_16_valid
  have hExtra : model_adv320B1Span3p72_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p72_1.extra.bound := by
    simp only [model_adv320B1Span3p72_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p72_1.signs i (model_adv320B1Span3p72_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p72_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p72_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p72_1 valid_adv320B1Span3p72_1
private def cap_adv320B1Span3p72_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(30047/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_2_1_valid : cap_adv320B1Span3p72_2_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_2_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30047/50000000:ℚ),(30047/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_2_2_valid : cap_adv320B1Span3p72_2_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_2_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_2_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997179266343/10000000000000:ℚ),(511411/100000000:ℚ),(60089/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_2_3_valid : cap_adv320B1Span3p72_2_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_2_3) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999717926783/1000000000000:ℚ),(8929/3125000:ℚ),(511411/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_2_4_valid : cap_adv320B1Span3p72_2_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_2_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_2_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_2_7_valid : cap_adv320B1Span3p72_2_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_2_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p72_2_16 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p72_2_16_valid : cap_adv320B1Span3p72_2_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p72_2_16) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p72_2 : ChartReplay 128 92 17 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 325117935068337996701684474482748167856243823545469174424357575139034712463121628492598324855355147529690386218809427257430253540954899379289145993697441845463551614052223883181667590298218033455003178950944831448075933141462136077079930188975183717640360127123299729878772334555867509136567859481108705838309886638664867582130263220996196244307066890253629853463128499459509856666683033723536115134447881955967834882775282861461007971118652282976168280257156655393292706567486811678086394307455728746757063425496504306010964992877806418657047691503844153566023794994693737145798321481352457286179822782123500817514691716522528713081474090846430881471504909219798439202679407971841183203422664773819960735935465539739444413679938141247688433103800530222059489941541169881619734346045708517854801542603351690726631831363699085687095229039325782402025731332996778131829719007496887267371023591050573897964602500675419851910789241942016330382264032049692701784504612938867886211277272054476595222922064045645937768476054570075474673619019797571510237268851437050283575051308201238276869374199540063352567985426503462853236330700270546295480259967856926070982558476028725818644765508448689715367257100464419610715045492713069134383099463128778904523386160610099652087386078857596510177185772497358441532815605373091238168728340204237765575578515442858508246862095530242024579400070786814253334866409784716042582299480459201597345220590194510938452696369573765435183535684134231926120227225945843201303589881878046853351573745147014479945146933269942343435921224386315580800859266885250762065459977127976665288547715298000706774739054262705190583841078362279634042972393631520701579901125447028220335993942285864238689306448244025039885475604137492694729449047048784417737357415396380782827331827281888251852267915766060951820433414438731854988777280031914793346672819432301124289301272863604512636209390915850020250793040309995190054984049572173375743637758435587579945999805729749206195132358758006456270923639477035070709594544673324070550329234694134380157335491669262711453773672355334174240969055452155559691168668523446281360999899941977238439980963652964470995550164214353422418913779569558994633546321875081595531471134283765201804078762870807173043415666800031890966480730264044613565264036433948590723762049157261843224783141192741741189472095848283219706516945767186729454117 j.val
  caps := ![cap_adv320B1Span3p72_0_2,cap_adv320B1Span3p72_2_1,cap_adv320B1Span3p72_2_2,cap_adv320B1Span3p72_2_3,cap_adv320B1Span3p72_2_4,cap_adv320B1Span3p72_0_1,cap_adv320B1Span3p72_1_4,cap_adv320B1Span3p72_2_7,cap_adv320B1Span3p72_1_5,cap_adv320B1Span3p72_0_0,cap_adv320B1Span3p72_1_10,cap_adv320B1Span3p72_1_11,cap_adv320B1Span3p72_1_12,cap_adv320B1Span3p72_0_7,cap_adv320B1Span3p72_0_8,cap_adv320B1Span3p72_1_16,cap_adv320B1Span3p72_2_16]
  extra := asRow 0 0

private def leaf_adv320B1Span3p72_2_0 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3547455568541267109625516426549314210912144745628954569372020531168263172563221213712578059261063427047294934990341682942772060297855672291740100942370933206862702480503652347473879632076757607684935746754205131800482129493323336395414364926656640 (-20429214334514391/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_1 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3547329787909640564374003934803615432010441839711947745574262753439599137023020988315294048775314032186628888504651225265353507278628937064976371518594990069240798544481204921178584228161051847409987373718526539109062943834875297184221073415266434 (-51071224913780244999/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_2 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3539241173839380858543092902241815461646485236749696626596255692296250771816063903499506791476436568567007547013987735272470678922537638756397376858667028814748391294155215429565125771245865474638722540108757344337175073583656344801147917756997762 (-2038190899430248821/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_3 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3537978314418429060378471321142086104963496909948414486954018117404209573679888833425745871647515090061005868501862425714724982014448225164809180988922976363397760427389016857840171244279078227684278796167759435824604125443185621605354525031288960 (-2037463668802755807/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_4 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3542325964016392406446229883394891913584752193579420305151479668569661585079639375814928594383932004355791642496422219741943522102962674504901773341138126645970442370960993012199450473516864566562409001285101894658773078437545336859320635675169024 (-127497961161857854167/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_5 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3543220519827652689004415194880486462121775291388355791885346683352662003138432347512845374161158438746314994154191872318388090321601215623455959351877513850568066851900035099673353310517155668378981119089633253038109660646294437800875375782219906 (-255060323887771030647/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_6 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3520414894636879831418208176876327678131428859608256292827556287786368988230010207949207636136511867283426106843426719508217522503846988617637209462945435040022969089592169536853777260458109912171727744969742833609163998271356613481782562959474816 (-1013674582102983951/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_7 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3521217114076405009442125576712669446740076278457146758589586634480886624545308414635332096667153045088237539636362384084449515788236562584878977365739253929768034453819512365624396900924931021888475408349067713022071629404685142299743799765237888 (-405562229348318961/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_8 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3513824291684057061593470439052900025127502020861572665105967484911046022091143793634017954983391590988933905412814899225305067289015080490889302370063741634850425664377561720443694335942727252301946908564419044536087854564536725372750435878617344 (-988063353322865361/244140625000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_9 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3527191342445088245603563481433168881816941064588395634210435836027801468078965206963383666247390176426622630886889038336443518774542556774914380537853394614237980748001004282938781444300886034742735497083940729579399033969320240380398781363908736 (-2031251591434755729/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_10 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3475268034994880660859682728625612684951416642155296619840432058652245114802720911305750939655505935147082925509267549996912135602174404305448085128805872048384994477245268357771255523410317428800767859592211135167501661947044515134855543276974208 (-2001349893592265397/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_11 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3478114105045808740208978595463187229873500525426371125917313302958731573551625110993918987427009347875503719968108124206739197288584848612809684510649661159480332494456195548415270352904886126031631186828359195912908360178875529754172048137244800 (-1001494437250572297/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_12 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3222041383043462790078967099931050992897425756369415373105832866897451006325645816543079702412719507096734997244896433273516290917806308141911535636141294835770075768289970597861738711935576917085872882851719435331986517650353979197858350506451072 (-1855520804581726821/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_13 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3071305837636593958319291727071747708249578587715821751783106889402353608860744573613438291269756571642293460624251912158445246208125611844230132720617558471101159965638902943656279509024903760660355791253046613119977849572638620683095984283234434 (-1768714654936856397/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_14 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3438957440541427334290560359093230804260263726470156070711133741253384958925948173770249554628204457226217295164994061064919128991362112594075391694152992387291669186234502200382877507296094337961258077825534381986409034551802275302425087716307072 (-7736090398139697/1953125000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_15 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3510605047247270305764082345093165222346607445683231404688791228494796362351076940213579963727611635856791498329176606357606926263196907767185646313988540522551994307053133825988985581681259544020777772761692266865198402731907394634898368718188674 (-505424953309189161/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_16 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3511878820332469919949743210662292769700369330472804323195316487024479976009019175990631339335022805590913700013047240252870397246740680109671771376493742849373257243390894312676264664184942906175146321851620465584728987477476459845506147286732928 (-2022433396802092803/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p72_2_17 : ReplayLeaf 92 17 := (decodeReplayLeaf 16 3547346431898791990653833981975103545748646748857103684037238292262014563251532154909007678226843878089690816614429499403903073828849731441847957394245376864033190875152363976856699872237838474431947147356069016803805045548238833824115463172718720 (-255357325070692293/62500000000000000:ℚ) true)

private def tree_adv320B1Span3p72_2 : ChartTree 92 17 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 2 false
                    (.split 1 false
                      (.split 1 true
                        (.split 2 true
                          (.split 2 false
                            (.split 1 false
                              (.split 2 true
                                (.split 1 true
                                  (.split 2 false
                                    (.leaf leaf_adv320B1Span3p72_2_0)
                                    (.leaf leaf_adv320B1Span3p72_2_1))
                                  (.leaf leaf_adv320B1Span3p72_2_2))
                                (.leaf leaf_adv320B1Span3p72_2_3))
                              (.leaf leaf_adv320B1Span3p72_2_4))
                            (.leaf leaf_adv320B1Span3p72_2_5))
                          (.leaf leaf_adv320B1Span3p72_2_6))
                        (.leaf leaf_adv320B1Span3p72_2_7))
                      (.leaf leaf_adv320B1Span3p72_2_8))
                    (.leaf leaf_adv320B1Span3p72_2_9))
                  (.leaf leaf_adv320B1Span3p72_2_10))
                (.leaf leaf_adv320B1Span3p72_2_11))
              (.leaf leaf_adv320B1Span3p72_2_12))
            (.leaf leaf_adv320B1Span3p72_2_13))
          (.leaf leaf_adv320B1Span3p72_2_14))
        (.leaf leaf_adv320B1Span3p72_2_15))
      (.leaf leaf_adv320B1Span3p72_2_16))
    (.leaf leaf_adv320B1Span3p72_2_17)

private theorem support_adv320B1Span3p72_2 : ∀ j, ((model_adv320B1Span3p72_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p72_2_0_valid : leaf_adv320B1Span3p72_2_0.Valid model_adv320B1Span3p72_2 ((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B1Span3p72_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_1_valid : leaf_adv320B1Span3p72_2_1.Valid model_adv320B1Span3p72_2 ((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p72_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_2_valid : leaf_adv320B1Span3p72_2_2.Valid model_adv320B1Span3p72_2 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p72_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_3_valid : leaf_adv320B1Span3p72_2_3.Valid model_adv320B1Span3p72_2 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p72_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_4_valid : leaf_adv320B1Span3p72_2_4.Valid model_adv320B1Span3p72_2 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p72_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_5_valid : leaf_adv320B1Span3p72_2_5.Valid model_adv320B1Span3p72_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p72_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_6_valid : leaf_adv320B1Span3p72_2_6.Valid model_adv320B1Span3p72_2 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p72_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_7_valid : leaf_adv320B1Span3p72_2_7.Valid model_adv320B1Span3p72_2 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p72_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_8_valid : leaf_adv320B1Span3p72_2_8.Valid model_adv320B1Span3p72_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p72_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_9_valid : leaf_adv320B1Span3p72_2_9.Valid model_adv320B1Span3p72_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p72_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_10_valid : leaf_adv320B1Span3p72_2_10.Valid model_adv320B1Span3p72_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p72_2_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_11_valid : leaf_adv320B1Span3p72_2_11.Valid model_adv320B1Span3p72_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p72_2_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_12_valid : leaf_adv320B1Span3p72_2_12.Valid model_adv320B1Span3p72_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p72_2_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_13_valid : leaf_adv320B1Span3p72_2_13.Valid model_adv320B1Span3p72_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p72_2_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_14_valid : leaf_adv320B1Span3p72_2_14.Valid model_adv320B1Span3p72_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p72_2_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_15_valid : leaf_adv320B1Span3p72_2_15.Valid model_adv320B1Span3p72_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p72_2_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_16_valid : leaf_adv320B1Span3p72_2_16.Valid model_adv320B1Span3p72_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p72_2_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p72_2_17_valid : leaf_adv320B1Span3p72_2_17.Valid model_adv320B1Span3p72_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p72_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p72_2_17 (by decide +kernel)

private theorem valid_adv320B1Span3p72_2 : tree_adv320B1Span3p72_2.Valid model_adv320B1Span3p72_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p72_2_0_valid,leaf_adv320B1Span3p72_2_1_valid⟩,leaf_adv320B1Span3p72_2_2_valid⟩,leaf_adv320B1Span3p72_2_3_valid⟩,leaf_adv320B1Span3p72_2_4_valid⟩,leaf_adv320B1Span3p72_2_5_valid⟩,leaf_adv320B1Span3p72_2_6_valid⟩,leaf_adv320B1Span3p72_2_7_valid⟩,leaf_adv320B1Span3p72_2_8_valid⟩,leaf_adv320B1Span3p72_2_9_valid⟩,leaf_adv320B1Span3p72_2_10_valid⟩,leaf_adv320B1Span3p72_2_11_valid⟩,leaf_adv320B1Span3p72_2_12_valid⟩,leaf_adv320B1Span3p72_2_13_valid⟩,leaf_adv320B1Span3p72_2_14_valid⟩,leaf_adv320B1Span3p72_2_15_valid⟩,leaf_adv320B1Span3p72_2_16_valid⟩,leaf_adv320B1Span3p72_2_17_valid⟩

theorem middlePrimal_replay_adv320B1Span3p72_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p72_2.orders model_adv320B1Span3p72_2.signs := by
    simpa only [model_adv320B1Span3p72_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p72_2.orders model_adv320B1Span3p72_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p72_2.orders model_adv320B1Span3p72_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p72_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p72_0_2_valid
    · exact cap_adv320B1Span3p72_2_1_valid
    · exact cap_adv320B1Span3p72_2_2_valid
    · exact cap_adv320B1Span3p72_2_3_valid
    · exact cap_adv320B1Span3p72_2_4_valid
    · exact cap_adv320B1Span3p72_0_1_valid
    · exact cap_adv320B1Span3p72_1_4_valid
    · exact cap_adv320B1Span3p72_2_7_valid
    · exact cap_adv320B1Span3p72_1_5_valid
    · exact cap_adv320B1Span3p72_0_0_valid
    · exact cap_adv320B1Span3p72_1_10_valid
    · exact cap_adv320B1Span3p72_1_11_valid
    · exact cap_adv320B1Span3p72_1_12_valid
    · exact cap_adv320B1Span3p72_0_7_valid
    · exact cap_adv320B1Span3p72_0_8_valid
    · exact cap_adv320B1Span3p72_1_16_valid
    · exact cap_adv320B1Span3p72_2_16_valid
  have hExtra : model_adv320B1Span3p72_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p72_2.extra.bound := by
    simp only [model_adv320B1Span3p72_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p72_2.signs i (model_adv320B1Span3p72_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p72_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p72_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p72_2 valid_adv320B1Span3p72_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p72_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p72_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p72_2 p ha hb X h

#print axioms solution
