-- Prove2me | solution 1 for Hlawka320.advB1Span9p54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:45:34.392241+00:00
-- url     : https://prove2.me/submissions/f17aa44d-9676-4792-844c-1c6e13fe1e81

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
private def cap_adv320B1Span9p54_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_0_valid : cap_adv320B1Span9p54_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_1_valid : cap_adv320B1Span9p54_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(10890869/100000000:ℚ),(1289179/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_2_valid : cap_adv320B1Span9p54_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_3_valid : cap_adv320B1Span9p54_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(1289179/100000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_4_valid : cap_adv320B1Span9p54_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_5_valid : cap_adv320B1Span9p54_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_6_valid : cap_adv320B1Span9p54_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_7_valid : cap_adv320B1Span9p54_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_8_valid : cap_adv320B1Span9p54_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_9_valid : cap_adv320B1Span9p54_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_10_valid : cap_adv320B1Span9p54_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_11_valid : cap_adv320B1Span9p54_0_11.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_11) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_12_valid : cap_adv320B1Span9p54_0_12.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_12) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(10261949/25000000:ℚ),(22438879/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_13_valid : cap_adv320B1Span9p54_0_13.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_13) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p54_0_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3336748673337/5000000000000:ℚ),(39167527/100000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p54_0_14_valid : cap_adv320B1Span9p54_0_14.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p54_0_14) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p54_0 : ChartReplay 128 59 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 1431136934551324075265447354172373935065112867081278955904532020906954594167502769641046217181937923207945613714495799929493895282579780912218308601626585718023349400036692261496936720732392102802753540441116634753813529727946273237208840464750924846804386614252616702723421291708811259600794478335069965156714681849301419842653983247775771344858561127497257011950555946888558410088900597053321172489356108781638181769718369221793696479318549917649906897692443625070812734485511359609808544043917030815081992034185262471067802757876035506414316057005899453629485807896448287410554144603568250117620822888379110440901682565641321227301364921971257346829853885344511109763740494166339888049098462185468589169901977814587268007904447906775489168149834318193647238960475117262582114302737052955507856523369578942829103896672796658579201726463711932549102762380721026227747246507500616802343972442721749257027857557692263767478849150013126454185266365230677751188226155723249255344233074957161037249038919794246312689145521982310748228350064917240266318755697587801160689115046845707617579684496740172553249285679936502368112583688463100889146251088534449118055652119168378949832005999925209296216483717480329598041762064345823993494295213642068992355949344168326899040365905771488203972795029841926077423147386586473535600232376536261198568834586204097491687883944206232232649274718146564549214465228467741630048463745467307392571320648586549136929205585468432343354632295656472848048074215457674110826354896985950985678392188271220 j.val
  caps := ![cap_adv320B1Span9p54_0_0,cap_adv320B1Span9p54_0_1,cap_adv320B1Span9p54_0_2,cap_adv320B1Span9p54_0_3,cap_adv320B1Span9p54_0_4,cap_adv320B1Span9p54_0_5,cap_adv320B1Span9p54_0_6,cap_adv320B1Span9p54_0_7,cap_adv320B1Span9p54_0_8,cap_adv320B1Span9p54_0_9,cap_adv320B1Span9p54_0_10,cap_adv320B1Span9p54_0_11,cap_adv320B1Span9p54_0_12,cap_adv320B1Span9p54_0_13,cap_adv320B1Span9p54_0_14]
  extra := asRow 0 0

private def leaf_adv320B1Span9p54_0_0 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3593426943796051134566436523255326652165120267834158670304995947209454821499395002840221163384434200953558933378126272563692429535981520627859600513587769406695678706107906695024206781627724828446839753985143914188775942107787113811883618840903808 (-3524180795032221729443187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_1 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3571187839362759091365882712690058322493358322757099189411691680227417615316201056515888655050288094142559749687335847388889032338063041950926328425707083648598576770833247056768378626204567476740180651133559654581432307664545569977278608090370178 (-3502370200857015359148153/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_2 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3557048080335455304705657309665285740885834690950106675920074886280367537071065651657480677589058606526376758284720965488251158747787756738982960630299987058197394672580420763760291696026182712689186038717858587833735671429396877312011548270948480 (-872125742844741683395053/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_3 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3505695825808788098250624540002467648845090758739390095543045122143154489775754666168285988549578896598308452447741933609832567039121676158663989814508218936958421128827665244412740689799810005307980613445216876749625413847412852624152499061219456 (-687628055078505994740231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_4 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3577653937983593992216475203568561739209747988945531962134468115170365895167161428135282174063590067977335056894194985242969040387083077234057873122867931031849058570381755766785529304334704440248521119521763449640417680675288897624042618395287680 (-109647242097755607431499/26609375000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_5 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3319138560803509514515685629034474601653865610236780800426536216803966618094256913602476860237496801555165266461775015601220171066809058132634114288207462260969565927535496635855550156883691680047477578587014350956000036428063039699052981254242432 (-1627589015570017664907057/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_6 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 2991184252510747579532270190565756218272623164570535431762363142443440242820008575293977265117215202010971232201254951626328161214533434608093456004134466750481600976455081206715678139955368981116175018731319782013732155610686653580818289822806146 (-2933543492131250294911257/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_7 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3583219958843714275964517403779681619295274680311717095982327468585760723398704671676686915394972182043904308732410484803011517101671226687711815243947010336551927752598503769776556833019443208191960138161409034104028742804992588583138731596877954 (-1757085269382388535618109/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_8 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3571791112340415757481112473738392948561453160668422375511895735475452178749240157298892843112364793778591693991561686715236517564402980496116149320288958539858680549532762676882318782798502987675894385164598609528510951976719604904752814476910722 (-1751480943025485924599883/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_9 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3579798173468528961375888385762413745848543291443229042951874941356670065280696534377037150832512568230751644344894649137902247205558694620336245772113492233852454317966000153228883513326855311832637335134868560538362200166389645824397097279828098 (-3510814631081223604942953/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_10 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 2564679425827816303895847016380832840697570268179036293655119052141608740787739124137224103932109523918146102216465278605209569043712255148222308007334254752523908258428150001021513377103793336478383599485762575745547741219970380445716272697872514 (-174415046054717568658887/42575000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_11 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 1860436690795240232081299905594952867558502319416053275193739395380147761229627404050048447356081501855225534971087321652280297214189153389593477488792288897996242849208406176912177295837565115102994262130779991291102197055170169384356304324223106 (-217615345782179634203871/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p54_0_12 : ReplayLeaf 59 15 := (decodeReplayLeaf 16 3562113322892894056832910423851951760401775939829153378129363490240979655268633375517288463565482717696067354727696561103600456605501947876557823527905881363805864186485205806363390916256795270611665119185046128864020910686476869227898137476751490 (-698694114264961480286877/170300000000000000000000:ℚ) true)

private def tree_adv320B1Span9p54_0 : ChartTree 59 15 :=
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
                      (.leaf leaf_adv320B1Span9p54_0_0)
                      (.leaf leaf_adv320B1Span9p54_0_1))
                    (.leaf leaf_adv320B1Span9p54_0_2))
                  (.leaf leaf_adv320B1Span9p54_0_3))
                (.leaf leaf_adv320B1Span9p54_0_4))
              (.leaf leaf_adv320B1Span9p54_0_5))
            (.leaf leaf_adv320B1Span9p54_0_6))
          (.leaf leaf_adv320B1Span9p54_0_7))
        (.leaf leaf_adv320B1Span9p54_0_8))
      (.split 1 false
        (.leaf leaf_adv320B1Span9p54_0_9)
        (.split 2 true
          (.leaf leaf_adv320B1Span9p54_0_10)
          (.leaf leaf_adv320B1Span9p54_0_11))))
    (.leaf leaf_adv320B1Span9p54_0_12)

private theorem support_adv320B1Span9p54_0 : ∀ j, ((model_adv320B1Span9p54_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p54_0_0_valid : leaf_adv320B1Span9p54_0_0.Valid model_adv320B1Span9p54_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span9p54_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_1_valid : leaf_adv320B1Span9p54_0_1.Valid model_adv320B1Span9p54_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span9p54_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_2_valid : leaf_adv320B1Span9p54_0_2.Valid model_adv320B1Span9p54_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p54_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_3_valid : leaf_adv320B1Span9p54_0_3.Valid model_adv320B1Span9p54_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p54_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_4_valid : leaf_adv320B1Span9p54_0_4.Valid model_adv320B1Span9p54_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p54_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_5_valid : leaf_adv320B1Span9p54_0_5.Valid model_adv320B1Span9p54_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span9p54_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_6_valid : leaf_adv320B1Span9p54_0_6.Valid model_adv320B1Span9p54_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p54_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_7_valid : leaf_adv320B1Span9p54_0_7.Valid model_adv320B1Span9p54_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span9p54_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_8_valid : leaf_adv320B1Span9p54_0_8.Valid model_adv320B1Span9p54_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span9p54_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_9_valid : leaf_adv320B1Span9p54_0_9.Valid model_adv320B1Span9p54_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span9p54_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_10_valid : leaf_adv320B1Span9p54_0_10.Valid model_adv320B1Span9p54_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span9p54_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_11_valid : leaf_adv320B1Span9p54_0_11.Valid model_adv320B1Span9p54_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span9p54_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p54_0_12_valid : leaf_adv320B1Span9p54_0_12.Valid model_adv320B1Span9p54_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p54_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span9p54_0_12 (by decide +kernel)

private theorem valid_adv320B1Span9p54_0 : tree_adv320B1Span9p54_0.Valid model_adv320B1Span9p54_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p54_0_0_valid,leaf_adv320B1Span9p54_0_1_valid⟩,leaf_adv320B1Span9p54_0_2_valid⟩,leaf_adv320B1Span9p54_0_3_valid⟩,leaf_adv320B1Span9p54_0_4_valid⟩,leaf_adv320B1Span9p54_0_5_valid⟩,leaf_adv320B1Span9p54_0_6_valid⟩,leaf_adv320B1Span9p54_0_7_valid⟩,leaf_adv320B1Span9p54_0_8_valid⟩,⟨leaf_adv320B1Span9p54_0_9_valid,⟨leaf_adv320B1Span9p54_0_10_valid,leaf_adv320B1Span9p54_0_11_valid⟩⟩⟩,leaf_adv320B1Span9p54_0_12_valid⟩

theorem middlePrimal_replay_adv320B1Span9p54_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p54_0.orders model_adv320B1Span9p54_0.signs := by
    simpa only [model_adv320B1Span9p54_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p54_0.orders model_adv320B1Span9p54_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p54_0.orders model_adv320B1Span9p54_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p54_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p54_0_0_valid
    · exact cap_adv320B1Span9p54_0_1_valid
    · exact cap_adv320B1Span9p54_0_2_valid
    · exact cap_adv320B1Span9p54_0_3_valid
    · exact cap_adv320B1Span9p54_0_4_valid
    · exact cap_adv320B1Span9p54_0_5_valid
    · exact cap_adv320B1Span9p54_0_6_valid
    · exact cap_adv320B1Span9p54_0_7_valid
    · exact cap_adv320B1Span9p54_0_8_valid
    · exact cap_adv320B1Span9p54_0_9_valid
    · exact cap_adv320B1Span9p54_0_10_valid
    · exact cap_adv320B1Span9p54_0_11_valid
    · exact cap_adv320B1Span9p54_0_12_valid
    · exact cap_adv320B1Span9p54_0_13_valid
    · exact cap_adv320B1Span9p54_0_14_valid
  have hExtra : model_adv320B1Span9p54_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p54_0.extra.bound := by
    simp only [model_adv320B1Span9p54_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p54_0.signs i (model_adv320B1Span9p54_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p54_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p54_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p54_0 valid_adv320B1Span9p54_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,false]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p54_0 p ha hb X h

#print axioms solution
