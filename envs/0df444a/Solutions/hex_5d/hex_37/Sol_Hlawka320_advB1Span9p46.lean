-- Prove2me | solution 1 for Hlawka320.advB1Span9p46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:32:19.372481+00:00
-- url     : https://prove2.me/submissions/266bfeb0-f3a2-418e-ae5e-c180a29fd996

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
private def cap_adv320B1Span9p46_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_0_valid : cap_adv320B1Span9p46_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_1_valid : cap_adv320B1Span9p46_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(1289179/100000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_2_valid : cap_adv320B1Span9p46_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_3_valid : cap_adv320B1Span9p46_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_4_valid : cap_adv320B1Span9p46_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(609477/10000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_5_valid : cap_adv320B1Span9p46_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_6_valid : cap_adv320B1Span9p46_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_7_valid : cap_adv320B1Span9p46_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(10261949/25000000:ℚ),(22438879/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_8_valid : cap_adv320B1Span9p46_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p46_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p46_0_9_valid : cap_adv320B1Span9p46_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p46_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p46_0 : ChartReplay 128 43 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 814992327240943582094844573586299168358124171353990486305452390196743329776447187405670669408275971030491362545652330649715747070054692553957216187116791581064443382755623768140214712818484673842369600047662581797795557183754960480636648823597382123351848075951214505750048782749864484674454248464983036998021478401322260006401299698895828164884459165541233900814109509258441371496018541198287538471748221650709398898983802930478776372330907585160612105355554831447043314363167865100419536519200504949919340565005811362576625182137716214012021172750677094531899079977785126532600922664407159269375988347146324348983547956628281560235991670168005822408142185060524132305797614050178643731640761491693240626265968729785186529531685077956879374591870351224345312609319573290570071222615015542950653380803503853455197439685918858994072048767228593605637234739108736651858626372034585015483296555810046716085057115691997202986099506595852620478020075020665386508256590523151956779656950371805867512660419507390589435131443992812898298604630493293373270174679547690867772896947208569385132688552940371951944985158315684 j.val
  caps := ![cap_adv320B1Span9p46_0_0,cap_adv320B1Span9p46_0_1,cap_adv320B1Span9p46_0_2,cap_adv320B1Span9p46_0_3,cap_adv320B1Span9p46_0_4,cap_adv320B1Span9p46_0_5,cap_adv320B1Span9p46_0_6,cap_adv320B1Span9p46_0_7,cap_adv320B1Span9p46_0_8,cap_adv320B1Span9p46_0_9]
  extra := asRow 0 0

private def leaf_adv320B1Span9p46_0_0 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3593564080889758625579854982627793823577196543932642574768729641325212443581090989721832362135229688725713248784808921190652792659632505940641986125304194097505118559069755778309460896189189472520334923461603400866466932048804943455193645143781632 (-1762157645695233643118187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_1 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3526280845911823867369069874217692347547429456447167330529910253894238314040737877077537153550175132826788980570726487933375161010052344248415703648337145741884993957877213407131628704817413801286856575628467837893171220479854128529532937824858368 (-864582144648747686732553/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_2 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3570765774886702956060644311613768573303914535114417561673906928750025517798155733231720739864853953188902732199000423375908005410859884270526020237801149730454642961456128324189566066941561097101813410800144126006409945243995273055711162786996480 (-350195634576422079873501/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_3 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3305983870674006699468161905592823069676762581068266064472523876228028355186193994885655426949638024181645572564503706588429466895251283196879510986090126200012888547737606678345152684774899447243760315572384182045305145754669546092717747060826242 (-3242276900462037958493187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_4 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3508912908350270606614172898359458904383846990488290498878194786928242796322896827860768970780621607511793743114824969003720652669477973454873317483584667880580945393189108732055145607106323503636122940300774274193205387799557558274325965505708293 (-688259067663953445266109/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_5 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3450991305166785394111406522331648966757353987915221788629474901497882090739588521830611878767261397008738522214665782764491012190061652857931804082471943722980998660598022579792313195048121946363222467980252179093049461367352427712678482434859138 (-3384489992548814972392953/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_6 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3442871226403420046275822007705776179804558682573555255298715426104824698964618604129519941405818422853097822920613778717875200271790475104660150814727999944936699190907801732822067275818538283605917313504947641672202643294269907289689641612501120 (-337652636381420409936807/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_7 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3525530173349497402597064766565657924232926345685126833112651372579645550867681786941908739413721423648245626145215827625796350037428214318897711357152381794383140010235157130689537918346539746851811242216075044576387687042334409377970928302252166 (-432199051099654463407449/106437500000000000000000:ℚ) true)
private def leaf_adv320B1Span9p46_0_8 : ReplayLeaf 43 10 := (decodeReplayLeaf 16 3575942810873618301418613264458275203014333912137059689533319452765993963950162486869624646078756469834401944394865289381059359954232871450797389216002345001934582358768251244719082790436608892976459564047027134663540225555402193926059620570345606 (-701406714384134226871347/170300000000000000000000:ℚ) true)

private def tree_adv320B1Span9p46_0 : ChartTree 43 10 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.leaf leaf_adv320B1Span9p46_0_0)
                  (.leaf leaf_adv320B1Span9p46_0_1))
                (.leaf leaf_adv320B1Span9p46_0_2))
              (.leaf leaf_adv320B1Span9p46_0_3))
            (.leaf leaf_adv320B1Span9p46_0_4))
          (.leaf leaf_adv320B1Span9p46_0_5))
        (.leaf leaf_adv320B1Span9p46_0_6))
      (.leaf leaf_adv320B1Span9p46_0_7))
    (.leaf leaf_adv320B1Span9p46_0_8)

private theorem support_adv320B1Span9p46_0 : ∀ j, ((model_adv320B1Span9p46_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p46_0_0_valid : leaf_adv320B1Span9p46_0_0.Valid model_adv320B1Span9p46_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span9p46_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_1_valid : leaf_adv320B1Span9p46_0_1.Valid model_adv320B1Span9p46_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span9p46_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_2_valid : leaf_adv320B1Span9p46_0_2.Valid model_adv320B1Span9p46_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span9p46_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_3_valid : leaf_adv320B1Span9p46_0_3.Valid model_adv320B1Span9p46_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p46_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_4_valid : leaf_adv320B1Span9p46_0_4.Valid model_adv320B1Span9p46_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p46_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_5_valid : leaf_adv320B1Span9p46_0_5.Valid model_adv320B1Span9p46_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span9p46_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_6_valid : leaf_adv320B1Span9p46_0_6.Valid model_adv320B1Span9p46_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span9p46_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_7_valid : leaf_adv320B1Span9p46_0_7.Valid model_adv320B1Span9p46_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span9p46_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p46_0_8_valid : leaf_adv320B1Span9p46_0_8.Valid model_adv320B1Span9p46_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p46_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span9p46_0_8 (by decide +kernel)

private theorem valid_adv320B1Span9p46_0 : tree_adv320B1Span9p46_0.Valid model_adv320B1Span9p46_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p46_0_0_valid,leaf_adv320B1Span9p46_0_1_valid⟩,leaf_adv320B1Span9p46_0_2_valid⟩,leaf_adv320B1Span9p46_0_3_valid⟩,leaf_adv320B1Span9p46_0_4_valid⟩,leaf_adv320B1Span9p46_0_5_valid⟩,leaf_adv320B1Span9p46_0_6_valid⟩,leaf_adv320B1Span9p46_0_7_valid⟩,leaf_adv320B1Span9p46_0_8_valid⟩

theorem middlePrimal_replay_adv320B1Span9p46_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p46_0.orders model_adv320B1Span9p46_0.signs := by
    simpa only [model_adv320B1Span9p46_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p46_0.orders model_adv320B1Span9p46_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p46_0.orders model_adv320B1Span9p46_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p46_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p46_0_0_valid
    · exact cap_adv320B1Span9p46_0_1_valid
    · exact cap_adv320B1Span9p46_0_2_valid
    · exact cap_adv320B1Span9p46_0_3_valid
    · exact cap_adv320B1Span9p46_0_4_valid
    · exact cap_adv320B1Span9p46_0_5_valid
    · exact cap_adv320B1Span9p46_0_6_valid
    · exact cap_adv320B1Span9p46_0_7_valid
    · exact cap_adv320B1Span9p46_0_8_valid
    · exact cap_adv320B1Span9p46_0_9_valid
  have hExtra : model_adv320B1Span9p46_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p46_0.extra.bound := by
    simp only [model_adv320B1Span9p46_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p46_0.signs i (model_adv320B1Span9p46_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p46_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p46_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p46_0 valid_adv320B1Span9p46_0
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
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p46_0 p ha hb X h

#print axioms solution
