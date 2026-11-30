-- Prove2me | solution 1 for Hlawka320.advB1Span3p33
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:32:28.101134+00:00
-- url     : https://prove2.me/submissions/97fe7222-c826-4aaf-85a3-3f29b83e5331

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
private def cap_adv320B1Span3p33_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_0_valid : cap_adv320B1Span3p33_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_1_valid : cap_adv320B1Span3p33_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_2_valid : cap_adv320B1Span3p33_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_3_valid : cap_adv320B1Span3p33_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_4_valid : cap_adv320B1Span3p33_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_5_valid : cap_adv320B1Span3p33_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_6_valid : cap_adv320B1Span3p33_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_7_valid : cap_adv320B1Span3p33_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_0_8_valid : cap_adv320B1Span3p33_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p33_0 : ChartReplay 128 24 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 266974839287218192954394702100742531841603127810718303486050326147466467312660234992162514541555358041981617620523111034073528139496086550257867048941863212410582630337358037806902340090570069652109519237851951411161900974153939112842130365218829262007775635071439803363100424332538534599056824304245655626550915258127778987099590979660287945743487107889814389901530816331012422532757486453186564390623294166603321822131814370115437031773173689482609853309529142465148295212236064749815807202657876118650921927539597880913453783254759579015665129280850574515787900869728825195325125886348161393088998674318851759257373610 j.val
  caps := ![cap_adv320B1Span3p33_0_0,cap_adv320B1Span3p33_0_1,cap_adv320B1Span3p33_0_2,cap_adv320B1Span3p33_0_3,cap_adv320B1Span3p33_0_4,cap_adv320B1Span3p33_0_5,cap_adv320B1Span3p33_0_6,cap_adv320B1Span3p33_0_7,cap_adv320B1Span3p33_0_8]
  extra := asRow 0 0

private def leaf_adv320B1Span3p33_0_0 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 373421077064531093959532888832753961614790899613272816489541671216043816940355923871557752673780323868318876038812772942487452813364136619655549707983336870259061763131582487210380159238010153325442081378269862171195808719098882191375036447383808 (-2018595603000532636341/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_1 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 2106114395047628274979798841959587255405543093479453164308474035945324701397740518981310446922263005810935227298009161444569445609388048032399401605369844532696419966589695263322190627749351924153003514385015375363749493676934825930198912362987650 (-38413297025778477/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_2 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 2306775526408771970407154935800635863464138354165724879028402858223128190055073962995410174948624007315870959467189992550091596912761478753182107193466887738783777766712927003815158504993856210883513824250376061426602294931127144471727575271366915 (-1995891683894393567769/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_3 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 2538261429864962286923067136109376482686682966568657172551010157812586011758661902669230803791020833616479280598839829333281992590895280628749865888176067407912380747483685366819795716242401860241326609264126613262887082040693829240981933211689088 (-254637880770441995511/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_4 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 893929669796211749351219362749119852995947145887683230808698914739274046983911978128640441233300131747210469685486859753916441644079824909660143026052805628822922982200395924493443842983676632043944269667158162614833466408392318782276443260584195 (-247771518949962667659/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_5 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 1096444040324931766725158783782271085713503293066893864334950298728016266587520480299025929777290342541229987852164335273218779497290677111074132649619617635546694937821825324577087145421142697707268426701000227145244261632423985299851403749466371 (-203459497997368001193/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_6 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 3432898846162009313620172782378880426157778673042760089655599306732983556709853229095640146278801524959177061979109231328881898948443482919385480141272321134565958919532879302938110950633451350013403813193029659689377394668509710576182693854208128 (-98847505655775531/25000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_0_7 : ReplayLeaf 24 9 := (decodeReplayLeaf 16 3239037578800382992309540067027579878094695273737596313897261027049303758542463229371832577123721842017011066376274851552150804198827470802467678369749163635774456597151272801036880790331320878455337546356782182338766568499830727113451535065776258 (-116581789040523351069/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p33_0 : ChartTree 24 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B1Span3p33_0_0)
          (.leaf leaf_adv320B1Span3p33_0_1))
        (.leaf leaf_adv320B1Span3p33_0_2))
      (.leaf leaf_adv320B1Span3p33_0_3))
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p33_0_4)
          (.leaf leaf_adv320B1Span3p33_0_5))
        (.leaf leaf_adv320B1Span3p33_0_6))
      (.leaf leaf_adv320B1Span3p33_0_7))

private theorem support_adv320B1Span3p33_0 : ∀ j, ((model_adv320B1Span3p33_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p33_0_0_valid : leaf_adv320B1Span3p33_0_0.Valid model_adv320B1Span3p33_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span3p33_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_1_valid : leaf_adv320B1Span3p33_0_1.Valid model_adv320B1Span3p33_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p33_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_2_valid : leaf_adv320B1Span3p33_0_2.Valid model_adv320B1Span3p33_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p33_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_3_valid : leaf_adv320B1Span3p33_0_3.Valid model_adv320B1Span3p33_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p33_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_4_valid : leaf_adv320B1Span3p33_0_4.Valid model_adv320B1Span3p33_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p33_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_5_valid : leaf_adv320B1Span3p33_0_5.Valid model_adv320B1Span3p33_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p33_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_6_valid : leaf_adv320B1Span3p33_0_6.Valid model_adv320B1Span3p33_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p33_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_0_7_valid : leaf_adv320B1Span3p33_0_7.Valid model_adv320B1Span3p33_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p33_0_7 (by decide +kernel)

private theorem valid_adv320B1Span3p33_0 : tree_adv320B1Span3p33_0.Valid model_adv320B1Span3p33_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p33_0_0_valid,leaf_adv320B1Span3p33_0_1_valid⟩,leaf_adv320B1Span3p33_0_2_valid⟩,leaf_adv320B1Span3p33_0_3_valid⟩,⟨⟨⟨leaf_adv320B1Span3p33_0_4_valid,leaf_adv320B1Span3p33_0_5_valid⟩,leaf_adv320B1Span3p33_0_6_valid⟩,leaf_adv320B1Span3p33_0_7_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p33_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p33_0.orders model_adv320B1Span3p33_0.signs := by
    simpa only [model_adv320B1Span3p33_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p33_0.orders model_adv320B1Span3p33_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p33_0.orders model_adv320B1Span3p33_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p33_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p33_0_0_valid
    · exact cap_adv320B1Span3p33_0_1_valid
    · exact cap_adv320B1Span3p33_0_2_valid
    · exact cap_adv320B1Span3p33_0_3_valid
    · exact cap_adv320B1Span3p33_0_4_valid
    · exact cap_adv320B1Span3p33_0_5_valid
    · exact cap_adv320B1Span3p33_0_6_valid
    · exact cap_adv320B1Span3p33_0_7_valid
    · exact cap_adv320B1Span3p33_0_8_valid
  have hExtra : model_adv320B1Span3p33_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p33_0.extra.bound := by
    simp only [model_adv320B1Span3p33_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p33_0.signs i (model_adv320B1Span3p33_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p33_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p33_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p33_0 valid_adv320B1Span3p33_0
private def cap_adv320B1Span3p33_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_1_5_valid : cap_adv320B1Span3p33_1_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_1_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p33_1_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p33_1_6_valid : cap_adv320B1Span3p33_1_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p33_1_6) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p33_1 : ChartReplay 128 44 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 57057414147559521224292114201488191911212553811077532552113786756802359825945653508419004751608644144480840065493694532317750201213160492922124539710574220333810859694633219832591488178797879598903620212680544900869008485923714563658798703484296576618344965064814999975823090854126435015142242246346077556435699121516714451338712716040339390891879859999910987747404814274464080691830266754979606934081053947281359875492129919733046739531819602568089907199589738966723218569636039060832351070307275510334787244595339352893304929025584089199182361252110104421031913825661834879960232267520890918458911226333761453449456419980797224000096464341174811034673989758479829868014628511524584377019757498414676125994356661324415770366437744588514713865152380945214270254100204679450285625652465009316179323055141451497607405271897783256569251095649970380489561977919940553007255174477858781113047298107948384653405418052318813304772979274380306041944178974520308156092521318377565849072917973734345153772248852724163474419044427300833828394663413175531643993829024114687984205173231680411991748816842239790048092934237024616662804099931970211466988 j.val
  caps := ![cap_adv320B1Span3p33_0_3,cap_adv320B1Span3p33_0_4,cap_adv320B1Span3p33_0_0,cap_adv320B1Span3p33_0_7,cap_adv320B1Span3p33_0_2,cap_adv320B1Span3p33_1_5,cap_adv320B1Span3p33_1_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p33_1_0 : ReplayLeaf 44 7 := (decodeReplayLeaf 12 16287365413635670022286192099551722725441355419649595007786027387222669736848934002728941588361543209646827307292727527544276967637777001388157479636304933210925256028119075089318707329 (-250139450128941528519/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_1 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1677393886146990585540507678132880744308280510118229060168633957773610462620871826827507995151739473753314432523456887274835725882841219127795967573819218026769318069732633895879651714059559146958063163368044118621861888394469609736046865807151233 (-977098398364463407269/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_2 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1044467779463231282365502952701482286024523890527681763182757624080663136044787812142375644556909073932045460815742926197155320111957964213104619656120766569067523980842919007694325057234698136577755049781585437486671686425312725271658157936697473 (-1992495990115028318763/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_3 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1063413588033828737923533785800458278357501453921763677273362554619590739630944949924901034540399020551449531379916439006683268198056815943139975498101713488419176621963732623853418453560391639531844137892938730154011495699507168806108074762190977 (-1978953948280293479277/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_4 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1729279321358974041081454442392536444035830054639880144021498541461323041871776714511135864547250832136956733739620772595550090989529137989763931813655890154836613873217341895049844258124836413153654470103339117025066328743970606504133939813576833 (-980175919446055267563/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_5 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1202063878219728480804134878543990701865372778833903750816785633500556972985479257318542562321297613471582487421105729490001113540511324450182587914119858929162609441209147520889095113164041077179674770273914799793941807600672861890478575364259969 (-124539930613194577011/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_6 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1335460867003638775163841770937911083778789380759061224937719921453712408752217573465336271459393061156118569225545791105706102382132953092001220180969371317127048050489112809284390309174423616883088132568163932974155134159747385938100504722722945 (-989575547633164931109/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_7 : ReplayLeaf 44 7 := (decodeReplayLeaf 11 2020406233469021913786261231933309821238488619369210233950004989205393196367790124487976229197436558302135860202129421221077261294448931898703413437813247827928051548289 (-24708024718448861631/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_8 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1955517757925801330595086020502419613749705389408480234905165082163977159563625754771492241801975982969261779308269761745715343801175115307217298545050880567881055951631867860736785518798648115142055051015338887328338513465349201304867108832129153 (-406088525179814234211/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_9 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 2071125604220836911765481935812587425716287964109945171707545016061066701679747112579927419428700162501551049092883829743293182421595499898569089871733699275017505808940195805553376454777657546065476633053254831100708227782818918472695424236507265 (-25378544711100166593/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_10 : ReplayLeaf 44 7 := (decodeReplayLeaf 13 73599710090434516025053066551242690209213850528539565922605375364498371753592756213688096899977569468279898613793687743230842729826899008369750829875951313330736117958590450288904554325133070173233281 (-501610676151143397057/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_11 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 659261873202831735364549764225966706749215460361970170183629793698405543209123223195584255547746587273922441388066279602147058021363875486161936424454095945524373631412329762132126016371954472264955783495289333504451812601413507185154912274223233 (-402280026554421938673/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_12 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 207740609887588742864509117706744076369319197993698008077849165019465571518514910547177344754684219006086926633876299812894546577237503412099364570401212676589272613710538742079841358391862334780412207579602912761203522577193844065828083595899009 (-406951389670947767529/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_13 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 161798797899919250165200840153261634986083964287745434242957906291562049310384722160358838523732298171405952917141126755559174978700677998397352022328465337827055194303026991755970916343743102098030952306455178672529985806093227815087561246999045 (-31761458204623807053/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_1_14 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 64091548913127366415483004236408481546447000191174231496502876297597163389822969154382327845588190379994573989577318863149413703736891753848864409083365896689231827727005759184918534667894779516094523542672837784196295332007023570723465106350339 (-3187589444238871923/781250000000000000:ℚ) true)

private def tree_adv320B1Span3p33_1 : ChartTree 44 7 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_adv320B1Span3p33_1_0)
      (.split 2 true
        (.leaf leaf_adv320B1Span3p33_1_1)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p33_1_2)
          (.leaf leaf_adv320B1Span3p33_1_3))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv320B1Span3p33_1_4)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p33_1_5)
          (.leaf leaf_adv320B1Span3p33_1_6)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B1Span3p33_1_7)
          (.leaf leaf_adv320B1Span3p33_1_8))
        (.split 2 true
          (.leaf leaf_adv320B1Span3p33_1_9)
          (.split 0 false
            (.leaf leaf_adv320B1Span3p33_1_10)
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p33_1_11)
                (.leaf leaf_adv320B1Span3p33_1_12))
              (.split 1 false
                (.leaf leaf_adv320B1Span3p33_1_13)
                (.leaf leaf_adv320B1Span3p33_1_14)))))))

private theorem support_adv320B1Span3p33_1 : ∀ j, ((model_adv320B1Span3p33_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p33_1_0_valid : leaf_adv320B1Span3p33_1_0.Valid model_adv320B1Span3p33_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span3p33_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_1_valid : leaf_adv320B1Span3p33_1_1.Valid model_adv320B1Span3p33_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p33_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_2_valid : leaf_adv320B1Span3p33_1_2.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p33_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_3_valid : leaf_adv320B1Span3p33_1_3.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p33_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_4_valid : leaf_adv320B1Span3p33_1_4.Valid model_adv320B1Span3p33_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv320B1Span3p33_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_5_valid : leaf_adv320B1Span3p33_1_5.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p33_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_6_valid : leaf_adv320B1Span3p33_1_6.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p33_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_7_valid : leaf_adv320B1Span3p33_1_7.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv320B1Span3p33_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_8_valid : leaf_adv320B1Span3p33_1_8.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p33_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_9_valid : leaf_adv320B1Span3p33_1_9.Valid model_adv320B1Span3p33_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p33_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_10_valid : leaf_adv320B1Span3p33_1_10.Valid model_adv320B1Span3p33_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p33_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_11_valid : leaf_adv320B1Span3p33_1_11.Valid model_adv320B1Span3p33_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p33_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_12_valid : leaf_adv320B1Span3p33_1_12.Valid model_adv320B1Span3p33_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p33_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_13_valid : leaf_adv320B1Span3p33_1_13.Valid model_adv320B1Span3p33_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p33_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_1_14_valid : leaf_adv320B1Span3p33_1_14.Valid model_adv320B1Span3p33_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv320B1Span3p33_1_14 (by decide +kernel)

private theorem valid_adv320B1Span3p33_1 : tree_adv320B1Span3p33_1.Valid model_adv320B1Span3p33_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p33_1_0_valid,⟨leaf_adv320B1Span3p33_1_1_valid,⟨leaf_adv320B1Span3p33_1_2_valid,leaf_adv320B1Span3p33_1_3_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p33_1_4_valid,⟨leaf_adv320B1Span3p33_1_5_valid,leaf_adv320B1Span3p33_1_6_valid⟩⟩,⟨⟨leaf_adv320B1Span3p33_1_7_valid,leaf_adv320B1Span3p33_1_8_valid⟩,⟨leaf_adv320B1Span3p33_1_9_valid,⟨leaf_adv320B1Span3p33_1_10_valid,⟨⟨leaf_adv320B1Span3p33_1_11_valid,leaf_adv320B1Span3p33_1_12_valid⟩,⟨leaf_adv320B1Span3p33_1_13_valid,leaf_adv320B1Span3p33_1_14_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p33_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p33_1.orders model_adv320B1Span3p33_1.signs := by
    simpa only [model_adv320B1Span3p33_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p33_1.orders model_adv320B1Span3p33_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p33_1.orders model_adv320B1Span3p33_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p33_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p33_0_3_valid
    · exact cap_adv320B1Span3p33_0_4_valid
    · exact cap_adv320B1Span3p33_0_0_valid
    · exact cap_adv320B1Span3p33_0_7_valid
    · exact cap_adv320B1Span3p33_0_2_valid
    · exact cap_adv320B1Span3p33_1_5_valid
    · exact cap_adv320B1Span3p33_1_6_valid
  have hExtra : model_adv320B1Span3p33_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p33_1.extra.bound := by
    simp only [model_adv320B1Span3p33_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p33_1.signs i (model_adv320B1Span3p33_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p33_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p33_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p33_1 valid_adv320B1Span3p33_1
private def model_adv320B1Span3p33_2 : ChartReplay 128 50 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 12726746057921129101148375018295778538714769521118313165002779636086899020304913421653678660440652603393483336181640245277831710762165511702382864748143727968003869143225354521715844500628842080927536425990332715645613552797544603934247474509332643176679369385963652885685145859640396817122206233479956643037953245425664944499451671004273950937802091525447065079373168174102002294352332356565927708514883139322612414089192414693209094195383431803936151745227331854564128442080477399861050802270921418525274095921214817349647207977700341840371940956808300496490566476516042753807603291129454169039727991199479226073290163061344529405697264382554200033023628930991277432526115474124560171855677440917743253365149414692868725336617481946499584830754025013902546776234812714133486478881918198541551386566320993201987059414850518091711001866967750201423334340778766817905014893284182621229887346135951834389874426065944606348021176682928128520242453890110135096215597698275890896461915993548664954619625917940667339552563320037335155975729685765881323869141774501615895621324260265684392020537896449200321977558047048826738670809457055855363385526161353479463014163252435356756830459191903533170352282390371296893069065975215382754431587256196157340989413139527702965423054166184654711017779619377740 j.val
  caps := ![cap_adv320B1Span3p33_0_3,cap_adv320B1Span3p33_0_4,cap_adv320B1Span3p33_0_0,cap_adv320B1Span3p33_0_7,cap_adv320B1Span3p33_0_2,cap_adv320B1Span3p33_0_5,cap_adv320B1Span3p33_1_5,cap_adv320B1Span3p33_1_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p33_2_0 : ReplayLeaf 50 8 := (decodeReplayLeaf 13 73566936081461077720095741834813472085254725860026294999177878915901282842521649453654296506388863185892456702442689770558699766196040246602972367967577887223830120580079293089529691852045146297495681 (-1992308723035822728069/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_1 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1995257665317608882677764922445991601947707757668783850948391736908760666494713485883383544979583606164010947978006628183494737002300168626965274262103885388393540619272484842994922683638209781185700406450394763431823695686793817701568682551148673 (-974089547138485959/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_2 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1028897861574731289939972194806053072506727172852019745527156735461114029110952213111597804407958329212404701327014134572763348966869429062232700879657227623785842280757861028720971803758784292916687554321946213332707552080909592535553679028576385 (-1990811282848852541439/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_3 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 899263378075368299381496619378446873268167031140445829656431737030709549965923846449316165344639788304913579497827855356640583828369737977089702907982867132076793382960422308963452206775586891603385392412317433435005742439401204818718153694609537 (-24735231516887944683/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_4 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1949672097210402903637495696999108755517125480244830319558429878943165277189938250422408797740405992586480282970194124780634060299149451525261543462142460944634918544812636049325629858832162089284687031577724408585624740542341137336316245625753729 (-972442927148447481/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_5 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1056093228204574888972117324258353057474419985768438506066743350935269799931333780607633195484098132488312430291979016165415963036609451131930557562846037292211753551258162465431458059243919151244132551602723689610358216283989305108842384434950273 (-19908227935036083093/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_6 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 959177363133854463536894396665281427517448114160146812965094612920868420672578144949777383492764860931360666865626188369246483968633769943419597542955661477870440334429816462976145324275464230154111322448980536942238517341820557299014183269109889 (-247362138074046939069/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_7 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 2117032409132733511132306410039111041874464342133391539388362371941507366188665295976910098480414934612480712094737675910469916090075152496232134185887494813862119718091197512550103751393675307337288452898795548999007829346579753186100651703976065 (-402513164113860279/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_8 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 2161163855201876049364282659851075202438877361130457716298873160202575656263338405028209905911246823998887482561632158362164378266658962081587749179094605178899646646205787992078418642243850487181906368809873524088685898922224721488221617651855489 (-250415681205568883853/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_9 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 244137836434806543316727946180173742791090269429537249798591896601433869658131309592004060556039406469325643050928870707660541363623898167690519160115481820681123423910855292188630033787038448192231387070804000993586907924949914031213934083240065 (-1000612268053586317743/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_10 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 614878761682712015975090242051954721199954907008461590782348336059502871282423363809386363504154403712659710709055340576753063279717429092337953405575432838416130211581509816234637101197737566040870962205194424884334427939445824034535771741053057 (-2011400341848983467293/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_11 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1030060310075219474587827389107912993154110067907403902998737860446959083995719062033116751392750596372726090636703178362680225340630475504985853982443738618141013135787168755421989045817404139128498857497536230778613676449321409290343188623511681 (-1016087385914478459873/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_12 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 137321480653278860112485869193379477131877235194202377086320302826129154541931465419123103187965915038467347823993036293736096572294780198020522550298769717148392269686469555458700062088147865526371609437109190346975035705700979645530015212630145 (-1270443118971525297/312500000000000000:ℚ) true)
private def leaf_adv320B1Span3p33_2_13 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 266899129748373878736884134136471624947321509927394075832394354352210657388522111138665009144145930249408274582501974086711691551627082152199644522280263789314186314351901116958873366107878671901559255939045179622488874816284276278774649438908675 (-1019703595234423307199/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p33_2 : ChartTree 50 8 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_adv320B1Span3p33_2_0)
      (.split 2 true
        (.leaf leaf_adv320B1Span3p33_2_1)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p33_2_2)
          (.leaf leaf_adv320B1Span3p33_2_3))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv320B1Span3p33_2_4)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p33_2_5)
          (.leaf leaf_adv320B1Span3p33_2_6)))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p33_2_7)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p33_2_8)
          (.split 0 false
            (.leaf leaf_adv320B1Span3p33_2_9)
            (.split 0 true
              (.split 2 false
                (.leaf leaf_adv320B1Span3p33_2_10)
                (.leaf leaf_adv320B1Span3p33_2_11))
              (.split 2 false
                (.leaf leaf_adv320B1Span3p33_2_12)
                (.leaf leaf_adv320B1Span3p33_2_13)))))))

private theorem support_adv320B1Span3p33_2 : ∀ j, ((model_adv320B1Span3p33_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p33_2_0_valid : leaf_adv320B1Span3p33_2_0.Valid model_adv320B1Span3p33_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span3p33_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_1_valid : leaf_adv320B1Span3p33_2_1.Valid model_adv320B1Span3p33_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p33_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_2_valid : leaf_adv320B1Span3p33_2_2.Valid model_adv320B1Span3p33_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p33_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_3_valid : leaf_adv320B1Span3p33_2_3.Valid model_adv320B1Span3p33_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p33_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_4_valid : leaf_adv320B1Span3p33_2_4.Valid model_adv320B1Span3p33_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv320B1Span3p33_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_5_valid : leaf_adv320B1Span3p33_2_5.Valid model_adv320B1Span3p33_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p33_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_6_valid : leaf_adv320B1Span3p33_2_6.Valid model_adv320B1Span3p33_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p33_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_7_valid : leaf_adv320B1Span3p33_2_7.Valid model_adv320B1Span3p33_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span3p33_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_8_valid : leaf_adv320B1Span3p33_2_8.Valid model_adv320B1Span3p33_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p33_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_9_valid : leaf_adv320B1Span3p33_2_9.Valid model_adv320B1Span3p33_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p33_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_10_valid : leaf_adv320B1Span3p33_2_10.Valid model_adv320B1Span3p33_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_adv320B1Span3p33_2_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_11_valid : leaf_adv320B1Span3p33_2_11.Valid model_adv320B1Span3p33_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span3p33_2_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_12_valid : leaf_adv320B1Span3p33_2_12.Valid model_adv320B1Span3p33_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv320B1Span3p33_2_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p33_2_13_valid : leaf_adv320B1Span3p33_2_13.Valid model_adv320B1Span3p33_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv320B1Span3p33_2_13 (by decide +kernel)

private theorem valid_adv320B1Span3p33_2 : tree_adv320B1Span3p33_2.Valid model_adv320B1Span3p33_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p33_2_0_valid,⟨leaf_adv320B1Span3p33_2_1_valid,⟨leaf_adv320B1Span3p33_2_2_valid,leaf_adv320B1Span3p33_2_3_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p33_2_4_valid,⟨leaf_adv320B1Span3p33_2_5_valid,leaf_adv320B1Span3p33_2_6_valid⟩⟩,⟨leaf_adv320B1Span3p33_2_7_valid,⟨leaf_adv320B1Span3p33_2_8_valid,⟨leaf_adv320B1Span3p33_2_9_valid,⟨⟨leaf_adv320B1Span3p33_2_10_valid,leaf_adv320B1Span3p33_2_11_valid⟩,⟨leaf_adv320B1Span3p33_2_12_valid,leaf_adv320B1Span3p33_2_13_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p33_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p33_2.orders model_adv320B1Span3p33_2.signs := by
    simpa only [model_adv320B1Span3p33_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p33_2.orders model_adv320B1Span3p33_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p33_2.orders model_adv320B1Span3p33_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p33_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p33_0_3_valid
    · exact cap_adv320B1Span3p33_0_4_valid
    · exact cap_adv320B1Span3p33_0_0_valid
    · exact cap_adv320B1Span3p33_0_7_valid
    · exact cap_adv320B1Span3p33_0_2_valid
    · exact cap_adv320B1Span3p33_0_5_valid
    · exact cap_adv320B1Span3p33_1_5_valid
    · exact cap_adv320B1Span3p33_1_6_valid
  have hExtra : model_adv320B1Span3p33_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p33_2.extra.bound := by
    simp only [model_adv320B1Span3p33_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p33_2.signs i (model_adv320B1Span3p33_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p33_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p33_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p33_2 valid_adv320B1Span3p33_2

private def model_adv320B1Span3p33_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p33_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29555657428210965563258664083985034543055255397171674424917075314287526018696676789234767545218751561786092512890143184996632391670098333112776669271017526949008871905863901469475529480350868242063360 (-1923458356077152103/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p33_3 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p33_3_0

private theorem support_adv320B1Span3p33_3 : ∀ j, ((model_adv320B1Span3p33_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p33_3_0_valid : leaf_adv320B1Span3p33_3_0.Valid model_adv320B1Span3p33_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p33_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p33_3 : tree_adv320B1Span3p33_3.Valid model_adv320B1Span3p33_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p33_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p33_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p33_3.orders model_adv320B1Span3p33_3.signs := by
    simpa only [model_adv320B1Span3p33_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p33_3.orders model_adv320B1Span3p33_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p33_3.orders model_adv320B1Span3p33_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p33_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p33_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p33_3.extra.bound := by
    simp only [model_adv320B1Span3p33_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p33_3.signs i (model_adv320B1Span3p33_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p33_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p33_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p33_3 valid_adv320B1Span3p33_3

private def model_adv320B1Span3p33_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p33_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 108574251999952868030566954615025270032360122404920625865095636436666527566919379364011124769292791814496765269638130895596881748761544444394052015888469792352233799743577748108142688919407803002289787124739136380928 (-2027715937010394433083/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p33_4 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p33_4_0

private theorem support_adv320B1Span3p33_4 : ∀ j, ((model_adv320B1Span3p33_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p33_4_0_valid : leaf_adv320B1Span3p33_4_0.Valid model_adv320B1Span3p33_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p33_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p33_4 : tree_adv320B1Span3p33_4.Valid model_adv320B1Span3p33_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p33_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p33_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p33_4.orders model_adv320B1Span3p33_4.signs := by
    simpa only [model_adv320B1Span3p33_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p33_4.orders model_adv320B1Span3p33_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p33_4.orders model_adv320B1Span3p33_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p33_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p33_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p33_4.extra.bound := by
    simp only [model_adv320B1Span3p33_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p33_4.signs i (model_adv320B1Span3p33_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p33_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p33_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p33_4 valid_adv320B1Span3p33_4

private def model_adv320B1Span3p33_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p33_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2228192663754106863550986550555568912265854236093310233026236069968282830447419517149530132518606660873268774612729862063418483461825294130817797677491635146724033866354930438044131364696749501402759933000928986473505610599888827066733894234636288 (-232123570683912431883/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p33_5 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p33_5_0

private theorem support_adv320B1Span3p33_5 : ∀ j, ((model_adv320B1Span3p33_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p33_5_0_valid : leaf_adv320B1Span3p33_5_0.Valid model_adv320B1Span3p33_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p33_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p33_5_0 (by decide +kernel)

private theorem valid_adv320B1Span3p33_5 : tree_adv320B1Span3p33_5.Valid model_adv320B1Span3p33_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p33_5_0_valid

theorem middlePrimal_replay_adv320B1Span3p33_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p33_5.orders model_adv320B1Span3p33_5.signs := by
    simpa only [model_adv320B1Span3p33_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p33_5.orders model_adv320B1Span3p33_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p33_5.orders model_adv320B1Span3p33_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p33_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p33_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p33_5.extra.bound := by
    simp only [model_adv320B1Span3p33_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p33_5.signs i (model_adv320B1Span3p33_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p33_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p33_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p33_5 valid_adv320B1Span3p33_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p33_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p33_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p33_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p33_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p33_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p33_5 p ha hb X h

#print axioms solution
