-- Prove2me | solution 1 for Hlawka320.advB1Span3p4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:40:29.470795+00:00
-- url     : https://prove2.me/submissions/80d89aef-df31-4872-9368-6a6831e67c7f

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
private def cap_adv320B1Span3p4_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_0_valid : cap_adv320B1Span3p4_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p4_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_1_valid : cap_adv320B1Span3p4_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p4_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_2_valid : cap_adv320B1Span3p4_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p4_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_3_valid : cap_adv320B1Span3p4_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p4_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_4_valid : cap_adv320B1Span3p4_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p4_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_5_valid : cap_adv320B1Span3p4_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p4_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p4_0_6_valid : cap_adv320B1Span3p4_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p4_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p4_0 : ChartReplay 128 39 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 20689279648128208762620760951201964981641168979193887546377108801238992226995244641937231401179125014465704849466556340246607559791001015023272658263692518470268083055981808754562240439442724711905999246643283823044030439203942772692701473583449809972390230634628126626540277169017204763162548363098134017487419274288524052843315002617765106805379634098196039487068008148621649879752485782622003652409987348703866136630225367075437966122574451452005879366128601297746012653789105964796072316476486708898792358988661299320280171272112830892267657869950790717134555260585218797841945829590675884806890146896589641622042927999315063106340961216914406092038828012283267488370245815144685155947109453628349014819910792648887233456627908068591344786639521771178511758373348504169719437556601817251536179203451732037271883262044940780127333015193990177892881488568125801594007637707511276606379356521134579515087526410344917578033873511932601716190265472974360007175336402781503339766214514700256143638974713234105027 j.val
  caps := ![cap_adv320B1Span3p4_0_0,cap_adv320B1Span3p4_0_1,cap_adv320B1Span3p4_0_2,cap_adv320B1Span3p4_0_3,cap_adv320B1Span3p4_0_4,cap_adv320B1Span3p4_0_5,cap_adv320B1Span3p4_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p4_0_0 : ReplayLeaf 39 7 := (decodeReplayLeaf 12 8975199894852220171384647896213130604826786535682900374815864221899998399204298585975083826260124849001084273441194193746674135147707234878171510596032230453990806165948540959661981952 (-101415508423312826397/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_1 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2624526131662550537033705904239729837153213018156918556712535206984279590057057391227284254736409305757005729462431159355976566153017263508823012112300570496342911583589927582924374270358177777771783972667248087116857974666275796038588226724700290 (-1937294898993945303/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_2 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2389865654256888199145188107657558816316123012814740832443142563852362426292279197432233293083052853792547432252242460579539433004110831969316548283478471178693497743244408761012553906198491864202174336769250472845191477358107124682776535869128962 (-2016941983463709153/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_3 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2601197614324355431706967233260900169982323543200149299061353409836102658576996665158673285604914483128897741404572912883024161739605589415656275114581097958878087641342284087681737154819336855029506189169110192790333101838901743865592897480130816 (-1993667540834674509/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_4 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2644232172019289673199447328358533590224516438277075818729876401456876826051034140184761786735416047054128092609919845504994317083830167450982349100841195292418478742524666808687086183746398326427739770486663291425308578987044980021052224707985664 (-19510849114025169/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_5 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1868120900208918127132037877254302061629308218285062208243523502548555002067707940523064797712001846749475636673343650648613352358478985306539573645764583307627090758042834952646607048791701530917974961343634981496325615248043896711981507172425858 (-397418163572863920963/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_6 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2605049226161148424501503184217828548249075703958561976922353105423633496673473534255806975862936539657383680035401370737048921142660293876752696123861330064365454132724267156839124435902547236928856728134800764012623867852405253693154557147459843 (-398775582662701467/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_7 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2645744014057288265924032890477441462597632616631394941947437571955570189999020403707681541840548066094524620594214871265496192170018722661894318749462272466139481069223564021623875455947060318942016222730733227082251124231388250135987170096414980 (-195129798864487269/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_8 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1870952227696686443614190474999882269724542864726963666334842445944285695115024078288800689146450020816682184546373997221287325950662809214363329776784977697581686446588545468579581729977870038053829269643046598742206829219525730996941457399812358 (-397429481195049500553/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_9 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1917293729846357065240164903077330593113989139641406142728025775685854023240034030686378516701446455586897462515574473166293973206029168723163749236108272258510583235067144006123564667684952938056444410154202201220770830541161930379361159163085062 (-12670958328234068409/3125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_0_10 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1857737317061836787782159830644388229115433286055200208461996065494977217488901307639294636114194678510678248751937893923219842130076870918201265747866233964396566389337074450042973321105401153640600278702751455311315147981544286453150921036890374 (-254233565255638530777/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p4_0 : ChartTree 39 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p4_0_0)
          (.leaf leaf_adv320B1Span3p4_0_1))
        (.leaf leaf_adv320B1Span3p4_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p4_0_3)
          (.leaf leaf_adv320B1Span3p4_0_4))
        (.leaf leaf_adv320B1Span3p4_0_5)))
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p4_0_6)
          (.leaf leaf_adv320B1Span3p4_0_7))
        (.leaf leaf_adv320B1Span3p4_0_8))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p4_0_9)
        (.leaf leaf_adv320B1Span3p4_0_10)))

private theorem support_adv320B1Span3p4_0 : ∀ j, ((model_adv320B1Span3p4_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p4_0_0_valid : leaf_adv320B1Span3p4_0_0.Valid model_adv320B1Span3p4_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p4_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_1_valid : leaf_adv320B1Span3p4_0_1.Valid model_adv320B1Span3p4_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p4_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_2_valid : leaf_adv320B1Span3p4_0_2.Valid model_adv320B1Span3p4_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p4_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_3_valid : leaf_adv320B1Span3p4_0_3.Valid model_adv320B1Span3p4_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p4_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_4_valid : leaf_adv320B1Span3p4_0_4.Valid model_adv320B1Span3p4_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p4_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_5_valid : leaf_adv320B1Span3p4_0_5.Valid model_adv320B1Span3p4_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p4_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_6_valid : leaf_adv320B1Span3p4_0_6.Valid model_adv320B1Span3p4_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p4_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_7_valid : leaf_adv320B1Span3p4_0_7.Valid model_adv320B1Span3p4_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p4_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_8_valid : leaf_adv320B1Span3p4_0_8.Valid model_adv320B1Span3p4_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p4_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_9_valid : leaf_adv320B1Span3p4_0_9.Valid model_adv320B1Span3p4_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p4_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_0_10_valid : leaf_adv320B1Span3p4_0_10.Valid model_adv320B1Span3p4_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span3p4_0_10 (by decide +kernel)

private theorem valid_adv320B1Span3p4_0 : tree_adv320B1Span3p4_0.Valid model_adv320B1Span3p4_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p4_0_0_valid,leaf_adv320B1Span3p4_0_1_valid⟩,leaf_adv320B1Span3p4_0_2_valid⟩,⟨⟨leaf_adv320B1Span3p4_0_3_valid,leaf_adv320B1Span3p4_0_4_valid⟩,leaf_adv320B1Span3p4_0_5_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p4_0_6_valid,leaf_adv320B1Span3p4_0_7_valid⟩,leaf_adv320B1Span3p4_0_8_valid⟩,⟨leaf_adv320B1Span3p4_0_9_valid,leaf_adv320B1Span3p4_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p4_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p4_0.orders model_adv320B1Span3p4_0.signs := by
    simpa only [model_adv320B1Span3p4_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p4_0.orders model_adv320B1Span3p4_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p4_0.orders model_adv320B1Span3p4_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p4_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p4_0_0_valid
    · exact cap_adv320B1Span3p4_0_1_valid
    · exact cap_adv320B1Span3p4_0_2_valid
    · exact cap_adv320B1Span3p4_0_3_valid
    · exact cap_adv320B1Span3p4_0_4_valid
    · exact cap_adv320B1Span3p4_0_5_valid
    · exact cap_adv320B1Span3p4_0_6_valid
  have hExtra : model_adv320B1Span3p4_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p4_0.extra.bound := by
    simp only [model_adv320B1Span3p4_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p4_0.signs i (model_adv320B1Span3p4_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p4_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p4_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p4_0 valid_adv320B1Span3p4_0
private def model_adv320B1Span3p4_1 : ChartReplay 128 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 267189556181268003130240230875556636972591981169452401343435729883116714680761208211667884853603701626432791391434300681378092642790062605180168270183186481812206597525256153719649825955315770908103515972692824659905417865454032500492192438625673549956885751828959208212989631115166109031135972558788679057570549604513163647228393502149642790165143368075592641741254028295987230255469462800605436524311733273617321280359621666350846779146031094049459265253272896380341230715749701194049655733333714805931792181545097290961293771108151469948405095947205924675190273754483879761291086913517019350361005836050840056717302448157189537566763029338216793622002034656614145644388798484582769156982272968635336614273056070568392247368635263103278210737490027196604518058180042818438518420511769424733746849937456518414852830876545874436617836518833560563877020924489459366086463766426713919915593296227962334798349226962559414654482714365052354573255146240604203714383138404419699353344616375 j.val
  caps := ![cap_adv320B1Span3p4_0_0,cap_adv320B1Span3p4_0_1,cap_adv320B1Span3p4_0_5,cap_adv320B1Span3p4_0_2,cap_adv320B1Span3p4_0_3,cap_adv320B1Span3p4_0_4,cap_adv320B1Span3p4_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p4_1_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 12 8961523576288946162609743090789125123141578180512771470127156175939900405610743113626532350839853283131233039976862604656249742115797521085807548918997944720632515473299203921042178304 (-507014402267844774831/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2623196904660446196668395377126519918330139480693933960435634986120064357277219088289911332868397237819210810165862988822890002029214979509073485930273816312224682251344883826691208066869111018464910703137196402270213302295040405561265555555713280 (-1937164307636349303/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2456186637448909005392725870601439867672225538881169428395776087757443153581120067209609696290722669536467689607180303375573922315529701047823271634474028406810684672396158968848692287116345620340200934742896847991833293753612719017366622102851714 (-2017533291955879341/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2600100283152314035253815465389451532626247690148174789956097673489249757109838671842757690978845446707047753982457942769636062261730377377583506555456491473288982683282829847511621821878688522967462976337746709091662292426641532261095667409322240 (-15954649426574869011/4000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2680394559433199402505992666764313003377584754654256960355609985321710820589166985364954785181763741980287080191425500755478496275148174653787133978521151042696531537464820655160644296480035307842490535714821743842483570798229981113561808025911552 (-977739398664253233/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1866786411726675080650366357589056060938422425104217669362132711270689970777766134126580056876036043210063624399072349422562369682724168475963045041669939109338529140439475999236347729799957327006464387290531560364623814507355728832574044817535106 (-9941411521519535199/2500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2631758114253636972548388195760281963066777977844028634543800007646473679455085201764042396431852505538235894803295422560500016186029713517083750829354207519661684679851481841170279596485225711535215030128920179541590361862749512003875281203335298 (-398947220236923048537/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2636106962010443092790996247725306286612842458281021942706914639928826081296786294552856975375467629111132500658909920544899673813744660582401663999851349261995011195398223440424268508805755996063492851941137243155964763091463625450743832405836037 (-1949235826553366241/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_8 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1865765684579818230241271099712885798711685783033941224546921948284856903843465920779557111427239381963716239586331680745685042861071021343674204547019050779302978313390367836005975487723479565524075123224700143138735826101323735912731901573861638 (-1242539450050179/312500000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_9 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1909838941804260164349785761640603836788423628088119072955142174993884345959828399650130195646732967395720663367859072946283917644485917751066999663356028797576938515822757026640329462967858553426093355594304716069120392885117884262705913915474182 (-2028210333762962109/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p4_1_10 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1856524728218445035282318022549729484528020390554537165371744884777836230426558809953865444223786078191654400783856729383844944781249479278283000423580978848363663160808324654709378032548376590143537991320247821636134363983822904055864643962503430 (-2034431443762682697/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p4_1 : ChartTree 38 7 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p4_1_0)
          (.leaf leaf_adv320B1Span3p4_1_1))
        (.leaf leaf_adv320B1Span3p4_1_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p4_1_3)
          (.leaf leaf_adv320B1Span3p4_1_4))
        (.leaf leaf_adv320B1Span3p4_1_5)))
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p4_1_6)
          (.leaf leaf_adv320B1Span3p4_1_7))
        (.leaf leaf_adv320B1Span3p4_1_8))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p4_1_9)
        (.leaf leaf_adv320B1Span3p4_1_10)))

private theorem support_adv320B1Span3p4_1 : ∀ j, ((model_adv320B1Span3p4_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p4_1_0_valid : leaf_adv320B1Span3p4_1_0.Valid model_adv320B1Span3p4_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p4_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_1_valid : leaf_adv320B1Span3p4_1_1.Valid model_adv320B1Span3p4_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p4_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_2_valid : leaf_adv320B1Span3p4_1_2.Valid model_adv320B1Span3p4_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p4_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_3_valid : leaf_adv320B1Span3p4_1_3.Valid model_adv320B1Span3p4_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p4_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_4_valid : leaf_adv320B1Span3p4_1_4.Valid model_adv320B1Span3p4_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p4_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_5_valid : leaf_adv320B1Span3p4_1_5.Valid model_adv320B1Span3p4_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p4_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_6_valid : leaf_adv320B1Span3p4_1_6.Valid model_adv320B1Span3p4_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p4_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_7_valid : leaf_adv320B1Span3p4_1_7.Valid model_adv320B1Span3p4_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p4_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_8_valid : leaf_adv320B1Span3p4_1_8.Valid model_adv320B1Span3p4_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p4_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_9_valid : leaf_adv320B1Span3p4_1_9.Valid model_adv320B1Span3p4_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p4_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p4_1_10_valid : leaf_adv320B1Span3p4_1_10.Valid model_adv320B1Span3p4_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p4_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span3p4_1_10 (by decide +kernel)

private theorem valid_adv320B1Span3p4_1 : tree_adv320B1Span3p4_1.Valid model_adv320B1Span3p4_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p4_1_0_valid,leaf_adv320B1Span3p4_1_1_valid⟩,leaf_adv320B1Span3p4_1_2_valid⟩,⟨⟨leaf_adv320B1Span3p4_1_3_valid,leaf_adv320B1Span3p4_1_4_valid⟩,leaf_adv320B1Span3p4_1_5_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p4_1_6_valid,leaf_adv320B1Span3p4_1_7_valid⟩,leaf_adv320B1Span3p4_1_8_valid⟩,⟨leaf_adv320B1Span3p4_1_9_valid,leaf_adv320B1Span3p4_1_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p4_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p4_1.orders model_adv320B1Span3p4_1.signs := by
    simpa only [model_adv320B1Span3p4_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p4_1.orders model_adv320B1Span3p4_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p4_1.orders model_adv320B1Span3p4_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p4_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p4_0_0_valid
    · exact cap_adv320B1Span3p4_0_1_valid
    · exact cap_adv320B1Span3p4_0_5_valid
    · exact cap_adv320B1Span3p4_0_2_valid
    · exact cap_adv320B1Span3p4_0_3_valid
    · exact cap_adv320B1Span3p4_0_4_valid
    · exact cap_adv320B1Span3p4_0_6_valid
  have hExtra : model_adv320B1Span3p4_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p4_1.extra.bound := by
    simp only [model_adv320B1Span3p4_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p4_1.signs i (model_adv320B1Span3p4_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p4_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p4_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p4_1 valid_adv320B1Span3p4_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p4_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p4_1 p ha hb X h

#print axioms solution
