-- Prove2me | solution 1 for Hlawka320.advB1Span9p44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:42:41.470766+00:00
-- url     : https://prove2.me/submissions/7a6c3bcd-00e9-44b9-8ea1-7a3d20219e16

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
private def cap_adv320B1Span9p44_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_0_valid : cap_adv320B1Span9p44_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_1_valid : cap_adv320B1Span9p44_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_2_valid : cap_adv320B1Span9p44_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_3_valid : cap_adv320B1Span9p44_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_4_valid : cap_adv320B1Span9p44_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_5_valid : cap_adv320B1Span9p44_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(10890869/100000000:ℚ),(1289179/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_6_valid : cap_adv320B1Span9p44_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_7_valid : cap_adv320B1Span9p44_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(609477/10000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_8_valid : cap_adv320B1Span9p44_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_9_valid : cap_adv320B1Span9p44_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_10_valid : cap_adv320B1Span9p44_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(10261949/25000000:ℚ),(22438879/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_11_valid : cap_adv320B1Span9p44_0_11.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_11) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p44_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p44_0_12_valid : cap_adv320B1Span9p44_0_12.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p44_0_12) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p44_0 : ChartReplay 128 59 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 503362658393473228756051761193085887444509481269469552518266756896388738817971121697724943207711959438124014644838048304708184842362408706708864787826194024377310569767828864332836906605994701279554364873831529689438456786796077047239592051899649911626333872268873769424151466424891467158448996537492242301678673055048865143212027197199295001373159158783080860293494927828364239301777008127537847753866578370017843484493548290462186375121096355938654538173010375017678424093098371254043594325635894815902825338542636715903942190057923390660195329659502658306431333015355008223600803216168194173129922435153562119152805753141538575192312012447059546236184345834205318382105986826204993350062871656152798968853299035708052115318383751068850899620911447058981873763950046829971048824536631998069886291674652682401529701692503908797086137774767949803861279408155232299047030911103391677091908015259922942161202688820536137926002582889622934765327977951463431933979895918501109008774652048695070872652631354056810495739955876395787008147635829147745147965200004839339093979544957594710743617709114463754325717785743929225772364579893495781674662174937299903372453712799079098867436393132285588232610422028538257419638880883978654594125127294659294190255408437404149644583313503353401782130225799846525794101809170409897539488871980297385318559360009672214583017632322858602626349662695885992053954916866757066767246592962590911083055667874880443541671540873603473511733630352188009922911398476693975429317546138326707137154040983740 j.val
  caps := ![cap_adv320B1Span9p44_0_0,cap_adv320B1Span9p44_0_1,cap_adv320B1Span9p44_0_2,cap_adv320B1Span9p44_0_3,cap_adv320B1Span9p44_0_4,cap_adv320B1Span9p44_0_5,cap_adv320B1Span9p44_0_6,cap_adv320B1Span9p44_0_7,cap_adv320B1Span9p44_0_8,cap_adv320B1Span9p44_0_9,cap_adv320B1Span9p44_0_10,cap_adv320B1Span9p44_0_11,cap_adv320B1Span9p44_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span9p44_0_0 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3592349877136621681381916097968129321856258856164219035250509880420816185076475873051822919076824555083033832322005296453308889455451581645973328150032950643945132116629909967012813368282927927903439580142306845631905305674174281662920835784732928 (-3523124474050129850693187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_1 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3495658979412215239285176017295249940787375572377030284005844692180685326268946829522150442116525710930886025060179047453482297353178448785859767142979152685566826441777443847228352146924532727260484221100462535701376759879274647847796051921719424 (-685659377167329305820231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_2 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3498258671539234548967556803356092192291132355105357084271708241754646832959947181554016112524292663213770356744382692335946653127562962473886389756993947787183061138355089202580581619380655863902242738913456115165250254720591345179601903617785986 (-3430846408211305256393187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_3 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3580446481590538973056984497883154152943463426844395394231253342104782601505432555256358657514614559923683233240203493623934547415467369698030724181434792045447551761311350595905894169656781181470500040130069802622377042693176555656873283439784196 (-877862605646931445982553/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_4 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3548630337240297659974512535242465756621399232450153185759341389691806120779102551642461669701581671172279500685828263942445098541209335569422179937922988528909487634476848129220234708902521401529959050991804051838617207847141069464066552930988292 (-1740123700212697007093187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_5 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3301846523999992131238455259844260436987706741907387374833283275936259123264244552252892251498700716680836577157717895935502068379518770195930917565075160831511431123237197082192629149137993744292356677763197286498329992197380977325490724073808002 (-1619109584948583594882057/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_6 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3510307408962409443139295314550306380665840388948510411411733627651449563984015794599964758329062292352882366588941156542110203169851411983654791326637574165471213325116149361441649659149239980298693562497453345555902931223795305394864568329130248 (-137706519828801250567017/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_7 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3438247609567502079944870094231458321032482893618131181266734415952694050021717240557393283100460408670677467486581604563776626305483094139088619209381618292294220073382010482762155795737262303318412948524062195227243880251211188101894198160298114 (-3371991835563139888275117/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_8 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3592193647642213452100323240610684476142116091128117969129988983639927773766392748611609411415944568442122663020452126713009096006270574062800955546842790735250412974322416233557219542263897497946867895052195097576579488489494885973731529127063816 (-1761485639569463202599883/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_9 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3589212758674471283351246361695556433461774951758052230740937492870629957276417496239874390363193129039765393055690286966732892744742217283797841531059844160403553324956374434966418857539885572224377702383123863938713210511404370893293088483901568 (-704009558484610736761347/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p44_0_10 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3593999064643779009256745234383671961164717666140406119832429489935935931393418275774643588389451785123075118958899443852689860993792813377732558740918142926099931588954862639789497780117653251273632826332647508978519448729835973512421034103500934 (-1762370957374167492041043/425750000000000000000000:ℚ) true)

private def tree_adv320B1Span9p44_0 : ChartTree 59 13 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 2 false
                  (.split 1 true
                    (.split 0 false
                      (.leaf leaf_adv320B1Span9p44_0_0)
                      (.leaf leaf_adv320B1Span9p44_0_1))
                    (.leaf leaf_adv320B1Span9p44_0_2))
                  (.leaf leaf_adv320B1Span9p44_0_3))
                (.leaf leaf_adv320B1Span9p44_0_4))
              (.leaf leaf_adv320B1Span9p44_0_5))
            (.leaf leaf_adv320B1Span9p44_0_6))
          (.leaf leaf_adv320B1Span9p44_0_7))
        (.leaf leaf_adv320B1Span9p44_0_8))
      (.leaf leaf_adv320B1Span9p44_0_9))
    (.leaf leaf_adv320B1Span9p44_0_10)

private theorem support_adv320B1Span9p44_0 : ∀ j, ((model_adv320B1Span9p44_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p44_0_0_valid : leaf_adv320B1Span9p44_0_0.Valid model_adv320B1Span9p44_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span9p44_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_1_valid : leaf_adv320B1Span9p44_0_1.Valid model_adv320B1Span9p44_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span9p44_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_2_valid : leaf_adv320B1Span9p44_0_2.Valid model_adv320B1Span9p44_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p44_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_3_valid : leaf_adv320B1Span9p44_0_3.Valid model_adv320B1Span9p44_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span9p44_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_4_valid : leaf_adv320B1Span9p44_0_4.Valid model_adv320B1Span9p44_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span9p44_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_5_valid : leaf_adv320B1Span9p44_0_5.Valid model_adv320B1Span9p44_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p44_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_6_valid : leaf_adv320B1Span9p44_0_6.Valid model_adv320B1Span9p44_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p44_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_7_valid : leaf_adv320B1Span9p44_0_7.Valid model_adv320B1Span9p44_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p44_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_8_valid : leaf_adv320B1Span9p44_0_8.Valid model_adv320B1Span9p44_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p44_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_9_valid : leaf_adv320B1Span9p44_0_9.Valid model_adv320B1Span9p44_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span9p44_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p44_0_10_valid : leaf_adv320B1Span9p44_0_10.Valid model_adv320B1Span9p44_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p44_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span9p44_0_10 (by decide +kernel)

private theorem valid_adv320B1Span9p44_0 : tree_adv320B1Span9p44_0.Valid model_adv320B1Span9p44_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p44_0_0_valid,leaf_adv320B1Span9p44_0_1_valid⟩,leaf_adv320B1Span9p44_0_2_valid⟩,leaf_adv320B1Span9p44_0_3_valid⟩,leaf_adv320B1Span9p44_0_4_valid⟩,leaf_adv320B1Span9p44_0_5_valid⟩,leaf_adv320B1Span9p44_0_6_valid⟩,leaf_adv320B1Span9p44_0_7_valid⟩,leaf_adv320B1Span9p44_0_8_valid⟩,leaf_adv320B1Span9p44_0_9_valid⟩,leaf_adv320B1Span9p44_0_10_valid⟩

theorem middlePrimal_replay_adv320B1Span9p44_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p44_0.orders model_adv320B1Span9p44_0.signs := by
    simpa only [model_adv320B1Span9p44_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p44_0.orders model_adv320B1Span9p44_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p44_0.orders model_adv320B1Span9p44_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p44_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p44_0_0_valid
    · exact cap_adv320B1Span9p44_0_1_valid
    · exact cap_adv320B1Span9p44_0_2_valid
    · exact cap_adv320B1Span9p44_0_3_valid
    · exact cap_adv320B1Span9p44_0_4_valid
    · exact cap_adv320B1Span9p44_0_5_valid
    · exact cap_adv320B1Span9p44_0_6_valid
    · exact cap_adv320B1Span9p44_0_7_valid
    · exact cap_adv320B1Span9p44_0_8_valid
    · exact cap_adv320B1Span9p44_0_9_valid
    · exact cap_adv320B1Span9p44_0_10_valid
    · exact cap_adv320B1Span9p44_0_11_valid
    · exact cap_adv320B1Span9p44_0_12_valid
  have hExtra : model_adv320B1Span9p44_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p44_0.extra.bound := by
    simp only [model_adv320B1Span9p44_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p44_0.signs i (model_adv320B1Span9p44_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p44_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p44_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p44_0 valid_adv320B1Span9p44_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p44_0 p ha hb X h

#print axioms solution
