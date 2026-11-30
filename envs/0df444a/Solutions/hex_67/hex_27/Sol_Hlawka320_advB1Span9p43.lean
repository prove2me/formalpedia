-- Prove2me | solution 1 for Hlawka320.advB1Span9p43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:48:10.653422+00:00
-- url     : https://prove2.me/submissions/347580bf-e2ac-46a4-94c0-03bd8e47605b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span9N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower320B1Span9N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span9N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span9N128 : supportGridAdverse375BLower320B1Span9N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_adv320B1Span9p43_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_0_valid : cap_adv320B1Span9p43_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_1_valid : cap_adv320B1Span9p43_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_2_valid : cap_adv320B1Span9p43_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(1289179/100000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_3_valid : cap_adv320B1Span9p43_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_4_valid : cap_adv320B1Span9p43_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_5_valid : cap_adv320B1Span9p43_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_6_valid : cap_adv320B1Span9p43_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_7_valid : cap_adv320B1Span9p43_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_8_valid : cap_adv320B1Span9p43_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_9_valid : cap_adv320B1Span9p43_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p43_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p43_0_10_valid : cap_adv320B1Span9p43_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p43_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p43_0 : ChartReplay 128 49 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 193831505881367468940969301438565366918741823352757307906216045571679275530364258339940056275120222859795737460828675392944887287954093832943082843755119010704235457096271451059466241115438487390093256013801873901669885234421298554907122348712233580910488541215874374987815885255429046354172579896821958859602919835622432909710348633238330526462042027713815807695172884860916097560881910227776470188476607978688405054270871253233588556097776853528097782746872876797012910598568510318700847268599107526244184161860255046173992603842963793825787031581532025118583757611658657934574008233654224893271855123434524162366064239897748534333882415070456271536271084837763835731302979235840060261462131945479164081922720134481895155161868591145558921907054118506516698495289943972179472018219201768579721658293892325874944906975240914487702355826680360589263927746211171944731667837445709793429079888121248935347750759774318611458796208695475984695015140547486817995345821228996971262315972883736694757507111592186525760237678939739791958329276268128551352571470861355077142171413066185549940084419070363976567689753905848779356018228408699555029520285659261998469365847509453095060880352773182295261240674226350530079858488044103441306851591031918816317296424389787362684083376 j.val
  caps := ![cap_adv320B1Span9p43_0_0,cap_adv320B1Span9p43_0_1,cap_adv320B1Span9p43_0_2,cap_adv320B1Span9p43_0_3,cap_adv320B1Span9p43_0_4,cap_adv320B1Span9p43_0_5,cap_adv320B1Span9p43_0_6,cap_adv320B1Span9p43_0_7,cap_adv320B1Span9p43_0_8,cap_adv320B1Span9p43_0_9,cap_adv320B1Span9p43_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span9p43_0_0 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3592751729193927667734844194004758287757700437225091850369119517316155933601780759029983564781190245711213878621677773935778654893317233433827884843894021195403957894096183649636515567363762611130209325211783391780908678095592755176723291040280706 (-1761759289771206294818187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_1 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3524974227646155665724139043594779505503611416759987317827293035888373215111480846121180357335762731313343288983361409611146122724491511268881865727414487574380326257767355746983113691937743767929133501021017031372067493418473437076305218783756418 (-1728523567913161439976843/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_2 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3487196774205194640649149128115817640390648446599823577502421467005972995456049001246666459125271434655525982571308171875604266560492679615146916133801926106647918422303165734960351631101120406936912895560958798746631893499484304636233103861092482 (-213749857906157911641123/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_3 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3565209521625848791778416085150051648545682357353686068451516334045599211622806584390270309982543247860352088691211916534710106820895780682698617510238280428363006568803017208421283026295047927254142168716057228677987126310903255182716935478358146 (-3496507057245338937293187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_4 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3186946633299823239391848613924672820334951136106062402227073291434439536570066345103802401240493541356841525137077177077127298646514576309443298858992407572655673038391534412260250287995001228685116470320482481977139545118655004571666412543795328 (-3125533434386757690284553/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_5 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3025903379456977780251501685118464787349274369810439136940450373234996123425258330447615285502205664450125540597577527978174330158233041683996673120006611272394348396801743695854012116344036744932532509238663902943792455415364904028051586124820610 (-2967593597810928518761257/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_6 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3515718033829926409165228477622245767565374316420308178320448248119305671749866116317602136019785761657749784916364739283593887002480147980487627941504577542473629022457345046472494110011843443617123531680785927839860996775773895993014034938261638 (-1723984687983361648781979/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_7 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3524102723369164556036712307122709394037903486107025353556329134465016418418011144286840673764142885019955970999179040159078807658789540779950363899428229295465397039257169050988471432143545743164721309418810187624560166421628944282657508702150790 (-172809622476529380268887/42575000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_8 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3472912402614877919904905426414257816203235398429404810970603063862692931124422042391686339153451296243787083258509957316696750743593069588601742236916952860492308833682548938746349355700696106659913693830860605517644969979050566196702254570176646 (-3405988615587942143262093/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p43_0_9 : ReplayLeaf 49 11 := (decodeReplayLeaf 16 3568833509329325339419929856100670200218766817591399036400509667075526243413495698457335148950388125565673828550848621675701929859704070958820848584400268091254233741968675830190452206596456257148985538967001920349544140430056644598668632897187974 (-1750030629447322772958957/425750000000000000000000:ℚ) true)

private def tree_adv320B1Span9p43_0 : ChartTree 49 11 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.leaf leaf_adv320B1Span9p43_0_0)
                    (.leaf leaf_adv320B1Span9p43_0_1))
                  (.leaf leaf_adv320B1Span9p43_0_2))
                (.leaf leaf_adv320B1Span9p43_0_3))
              (.leaf leaf_adv320B1Span9p43_0_4))
            (.leaf leaf_adv320B1Span9p43_0_5))
          (.leaf leaf_adv320B1Span9p43_0_6))
        (.leaf leaf_adv320B1Span9p43_0_7))
      (.leaf leaf_adv320B1Span9p43_0_8))
    (.leaf leaf_adv320B1Span9p43_0_9)

private theorem support_adv320B1Span9p43_0 : ∀ j, ((model_adv320B1Span9p43_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p43_0_0_valid : leaf_adv320B1Span9p43_0_0.Valid model_adv320B1Span9p43_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv320B1Span9p43_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_1_valid : leaf_adv320B1Span9p43_0_1.Valid model_adv320B1Span9p43_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p43_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_2_valid : leaf_adv320B1Span9p43_0_2.Valid model_adv320B1Span9p43_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p43_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_3_valid : leaf_adv320B1Span9p43_0_3.Valid model_adv320B1Span9p43_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p43_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_4_valid : leaf_adv320B1Span9p43_0_4.Valid model_adv320B1Span9p43_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span9p43_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_5_valid : leaf_adv320B1Span9p43_0_5.Valid model_adv320B1Span9p43_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p43_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_6_valid : leaf_adv320B1Span9p43_0_6.Valid model_adv320B1Span9p43_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span9p43_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_7_valid : leaf_adv320B1Span9p43_0_7.Valid model_adv320B1Span9p43_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span9p43_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_8_valid : leaf_adv320B1Span9p43_0_8.Valid model_adv320B1Span9p43_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p43_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p43_0_9_valid : leaf_adv320B1Span9p43_0_9.Valid model_adv320B1Span9p43_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p43_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span9p43_0_9 (by decide +kernel)

private theorem valid_adv320B1Span9p43_0 : tree_adv320B1Span9p43_0.Valid model_adv320B1Span9p43_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p43_0_0_valid,leaf_adv320B1Span9p43_0_1_valid⟩,leaf_adv320B1Span9p43_0_2_valid⟩,leaf_adv320B1Span9p43_0_3_valid⟩,leaf_adv320B1Span9p43_0_4_valid⟩,leaf_adv320B1Span9p43_0_5_valid⟩,leaf_adv320B1Span9p43_0_6_valid⟩,leaf_adv320B1Span9p43_0_7_valid⟩,leaf_adv320B1Span9p43_0_8_valid⟩,leaf_adv320B1Span9p43_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span9p43_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p43_0.orders model_adv320B1Span9p43_0.signs := by
    simpa only [model_adv320B1Span9p43_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p43_0.orders model_adv320B1Span9p43_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p43_0.orders model_adv320B1Span9p43_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p43_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p43_0_0_valid
    · exact cap_adv320B1Span9p43_0_1_valid
    · exact cap_adv320B1Span9p43_0_2_valid
    · exact cap_adv320B1Span9p43_0_3_valid
    · exact cap_adv320B1Span9p43_0_4_valid
    · exact cap_adv320B1Span9p43_0_5_valid
    · exact cap_adv320B1Span9p43_0_6_valid
    · exact cap_adv320B1Span9p43_0_7_valid
    · exact cap_adv320B1Span9p43_0_8_valid
    · exact cap_adv320B1Span9p43_0_9_valid
    · exact cap_adv320B1Span9p43_0_10_valid
  have hExtra : model_adv320B1Span9p43_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p43_0.extra.bound := by
    simp only [model_adv320B1Span9p43_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p43_0.signs i (model_adv320B1Span9p43_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p43_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p43_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p43_0 valid_adv320B1Span9p43_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p43_0 p ha hb X h

#print axioms solution
