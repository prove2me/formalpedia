-- Prove2me | solution 1 for Hlawka320.advB1Span3p31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:32:21.571146+00:00
-- url     : https://prove2.me/submissions/337a66e8-eacc-497b-8a87-bb24d25abc90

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
private def cap_adv320B1Span3p31_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_0_valid : cap_adv320B1Span3p31_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_1_valid : cap_adv320B1Span3p31_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_2_valid : cap_adv320B1Span3p31_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_3_valid : cap_adv320B1Span3p31_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_4_valid : cap_adv320B1Span3p31_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_5_valid : cap_adv320B1Span3p31_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_6_valid : cap_adv320B1Span3p31_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_7_valid : cap_adv320B1Span3p31_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_0_8_valid : cap_adv320B1Span3p31_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p31_0 : ChartReplay 128 37 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 5458946735158864498004033756009580120110424608781508807153056425387822061841280383237359403517114690994890494971448245588176710784339438480570275647424159116799761784882494997461502589029993681677184644206448871445020295199976637360071351863562182392647285954527111608392573568085980110206286242312485913302598774908484216718630396296752010035488930928214995636805462813689201204566451458943091588946656435495313034314048551535642985905275711106086537703827088208424595662472591534392709323618496937316870964224785521962439846090251626437741559241694503333722853877061630570582028635960422604826790417250742257198297859100920664050071785310471327790750070560186533542799751546406712521774752888168102218956539483866623178355422847966057820865950513825567894852415627637691761295420117057181405209729517616012323983762042176068202105273000325608206070830571343126097555102575729071171907592331911287583848745875070145667751865986589282951348613724444326011937 j.val
  caps := ![cap_adv320B1Span3p31_0_0,cap_adv320B1Span3p31_0_1,cap_adv320B1Span3p31_0_2,cap_adv320B1Span3p31_0_3,cap_adv320B1Span3p31_0_4,cap_adv320B1Span3p31_0_5,cap_adv320B1Span3p31_0_6,cap_adv320B1Span3p31_0_7,cap_adv320B1Span3p31_0_8]
  extra := asRow 0 0

private def leaf_adv320B1Span3p31_0_0 : ReplayLeaf 37 9 := (decodeReplayLeaf 15 69040614317806011818137210438223478668798315186856365005721382161385478618236159283008361335697048140654008051464546463063962221686414846356683106361117620753222225929652663611781202064375673762392310447195214815980301048419971328 (-126184168793744090073/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_1 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 1316581191591811988665062275865563599738366865878956260813484307730162921053147944172888940327713786848228110594360677346510827314113795763130462511583031323118450572667345950715736278325654129402123962925532904808078867153657400140291972864499842 (-1927139101781017441317/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_2 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 608728430010977421720248843285413828741121501584081137804164181645919147377851153270136427144100131083945460444893090584217146777994196380590629190409688910407229650810210082763286501249603883093264729739289762686081547058888614438101543201100035 (-406517790967150323759/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_3 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 1258175167578550465361878123366075206010284378807580703497089804771601162138410093459711578865201028400818965979270864193305423090223045700578574140759457136820369464320718972887769255233422744718763765450391567333109328475203005841624455326355584 (-1998240619019181603963/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_4 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 1230884443132929433109263744291092420198609594140150665666834748307762000929367821394930453189541402258689855629193788160945799569302703643865796742613426115920615368887794158370906264099681906277606208010322707210990733390174412388362656069222528 (-49925516741472562161/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_5 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 2960043244621836620214609435345967484531831403066680456213289486830278959359468479502859206561259408029191887242001403197049223279637013179448583132075080472285347024268251282832233206441743709677624886807429241921480562047236996837397496758599808 (-1704640327680499966443/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_6 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 601858291390600930856116501412159041977339839879891515023071828990109711433235752214211553586350849477943897899375243539240463444616811265640786226538131787621608031467354524613374449144962032511263022649564808523131637533542200242204740482683143 (-1001388036601626297027/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_7 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 2433805004207114820505486561636985565284916016412599816506644970003920094425273830198703452633935971590336264891264818168124207671520314952372748696960925206369925926937216827145888972337758687879776661489198914921435446967506224660881114144600194 (-998056263034446613071/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_8 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 668037761604443287311008160168462292787703750322909950687023559460953952875996905134218140672582420001391365113761555836860362233708582953952038222323113112078141995300248786079258199218536574835917053105537656916719287625354173499200922458894599 (-201503193323951097741/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_9 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 1996230309829141696352012521470458899318933257637494389012325961078576966194489188603369482008430167464343883494428150366873483389924040395073842790228508013753214285430439989476633925296469290055989997722380665861874526954256045283657793778344066 (-30627237938061042459/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_0_10 : ReplayLeaf 37 9 := (decodeReplayLeaf 16 3272391586073069734843972302784925498861479427035308141412403129750998905704498110765777780753649418085367230851114744564417733600590690078558695292936582746352463820005173450684993716273343969367663336171127221637788705747258841756365146482487424 (-1884516651915155826999/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p31_0 : ChartTree 37 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B1Span3p31_0_0)
          (.leaf leaf_adv320B1Span3p31_0_1))
        (.leaf leaf_adv320B1Span3p31_0_2))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p31_0_3)
          (.leaf leaf_adv320B1Span3p31_0_4))
        (.leaf leaf_adv320B1Span3p31_0_5)))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p31_0_6)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p31_0_7)
            (.leaf leaf_adv320B1Span3p31_0_8)))
        (.leaf leaf_adv320B1Span3p31_0_9))
      (.leaf leaf_adv320B1Span3p31_0_10))

private theorem support_adv320B1Span3p31_0 : ∀ j, ((model_adv320B1Span3p31_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p31_0_0_valid : leaf_adv320B1Span3p31_0_0.Valid model_adv320B1Span3p31_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span3p31_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_1_valid : leaf_adv320B1Span3p31_0_1.Valid model_adv320B1Span3p31_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p31_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_2_valid : leaf_adv320B1Span3p31_0_2.Valid model_adv320B1Span3p31_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p31_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_3_valid : leaf_adv320B1Span3p31_0_3.Valid model_adv320B1Span3p31_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span3p31_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_4_valid : leaf_adv320B1Span3p31_0_4.Valid model_adv320B1Span3p31_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p31_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_5_valid : leaf_adv320B1Span3p31_0_5.Valid model_adv320B1Span3p31_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_adv320B1Span3p31_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_6_valid : leaf_adv320B1Span3p31_0_6.Valid model_adv320B1Span3p31_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p31_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_7_valid : leaf_adv320B1Span3p31_0_7.Valid model_adv320B1Span3p31_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p31_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_8_valid : leaf_adv320B1Span3p31_0_8.Valid model_adv320B1Span3p31_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B1Span3p31_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_9_valid : leaf_adv320B1Span3p31_0_9.Valid model_adv320B1Span3p31_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p31_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_0_10_valid : leaf_adv320B1Span3p31_0_10.Valid model_adv320B1Span3p31_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p31_0_10 (by decide +kernel)

private theorem valid_adv320B1Span3p31_0 : tree_adv320B1Span3p31_0.Valid model_adv320B1Span3p31_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p31_0_0_valid,leaf_adv320B1Span3p31_0_1_valid⟩,leaf_adv320B1Span3p31_0_2_valid⟩,⟨⟨leaf_adv320B1Span3p31_0_3_valid,leaf_adv320B1Span3p31_0_4_valid⟩,leaf_adv320B1Span3p31_0_5_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p31_0_6_valid,⟨leaf_adv320B1Span3p31_0_7_valid,leaf_adv320B1Span3p31_0_8_valid⟩⟩,leaf_adv320B1Span3p31_0_9_valid⟩,leaf_adv320B1Span3p31_0_10_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p31_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p31_0.orders model_adv320B1Span3p31_0.signs := by
    simpa only [model_adv320B1Span3p31_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p31_0.orders model_adv320B1Span3p31_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p31_0.orders model_adv320B1Span3p31_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p31_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p31_0_0_valid
    · exact cap_adv320B1Span3p31_0_1_valid
    · exact cap_adv320B1Span3p31_0_2_valid
    · exact cap_adv320B1Span3p31_0_3_valid
    · exact cap_adv320B1Span3p31_0_4_valid
    · exact cap_adv320B1Span3p31_0_5_valid
    · exact cap_adv320B1Span3p31_0_6_valid
    · exact cap_adv320B1Span3p31_0_7_valid
    · exact cap_adv320B1Span3p31_0_8_valid
  have hExtra : model_adv320B1Span3p31_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p31_0.extra.bound := by
    simp only [model_adv320B1Span3p31_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p31_0.signs i (model_adv320B1Span3p31_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p31_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p31_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p31_0 valid_adv320B1Span3p31_0
private def model_adv320B1Span3p31_1 : ChartReplay 128 47 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 25226723947803291705090301408480956027784555645535272064718968838224479416722282807151542767265720358357462273159689789537934926762951780427330369695380130138766934340384942848810842877531257486585425759784282673138080314514031405971866835450106690516103884545367646478369856647907960740816054574194269289780268195272624495864558397189852057912518781109007080422879158837600894865202577381546844355414802134005989283585224631122568372445238776030499330524005505186928703852958942604219943374429463481466812272672499445637627869515813461667839975461964537430350395119666869435015930217973388491692603504980063690942046705608651741792770893167862958918066779913839276589402729012906854298251664988528003260453364065677911451639434869629843609276702351400671839748247204190601311487068353690312233820618785455013554004987339999049305375409809891187206089936518542064574679296481927047014961052536795932352839798615853503124892036479888341843943626098451988703498173021929450430194385418954005258578952198361170482483800633069138076038976554024215811755703501093694162387124712440173076084055653446891814441799168635460057872346998677921339527209348060860525210475568364523179158590630757139445434028233969044582746609080 j.val
  caps := ![cap_adv320B1Span3p31_0_0,cap_adv320B1Span3p31_0_4,cap_adv320B1Span3p31_0_7,cap_adv320B1Span3p31_0_2,cap_adv320B1Span3p31_0_3,cap_adv320B1Span3p31_0_6,cap_adv320B1Span3p31_0_1,cap_adv320B1Span3p31_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p31_1_0 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 622579276475431662032082547584264115272757599720227259690539589757201983699072819606331901851706941853310388291793389588672914403191928751391050779677187697630355678072807619094431438579900275863810334873756761861372502269253648844014175742296320 (-201527632119182178951/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_1 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3049624606379565672202573580509203034186186728225344924345227084856569836047763567163087088087424513345982051453295710840295125406885647455735624184693993897390354389738515825359441615215957094922861626268501587412416607686097104537519269753081986 (-1012553173032647241/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_2 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2824350505353162458309141941624248392742885939822789002471150448750788415983068264929653061012391884055404467833296349710500601521408224187407842173707332795018521133688663506706011065119820855637830789083298831020316004376853315188397854328946818 (-78919955059914081273/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_3 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 1553513560493095041204974548605505477558501289611469187756633842538856485803071510931397682086870759679324740800990929152264017476756781610054912888366418424189119956599746659207156792729813481739115404491565767765765441124991933417989247468167298 (-406265587088064382209/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_4 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2995296411802118016682922904890980283397274782250728427800211518828099515132411187923274351807396822030788585231209328441200616851397527137486395530976722570533800714232068424274637625615955167602737440873224969848770930898784996157578787127636098 (-974544032894866387539/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_5 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2955494486666699334934728909843161332854494548372193767996496929322390959314862545313213245239775361311141009569069572105223018428588476762430362496153102457306817697472377052947716629505336473650542883070214852986861074960925028643128670085644418 (-405834001838371863/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_6 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3439628253212148012573629679380007185853956023311063640313673850701610970101918410639496907246058333514473128679593973708282472465689813844492245230684949548384244861361584482593339522761820773144249931996976937510671231204518403948535520684880002 (-396165093204211383/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_7 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2968162177320219597702648114932295838852902455893232700438614263446457025159918954724834580785318741835118867288075246325882075676356609224756964060947343746629858240267574425707721519498179490289898893395070316328840285599122648047354819702837378 (-502376180955981939/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_1_8 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3252631368099063715742909797795444949475042105284736555235865728428471737909833010145255510419945946155355721319734836029244025942532334787188341154318840318025094953140740250940379729967339007431610949258753201739272419957771110715609570195894402 (-385549781379989726319/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p31_1 : ChartTree 47 8 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p31_1_0)
            (.leaf leaf_adv320B1Span3p31_1_1))
          (.leaf leaf_adv320B1Span3p31_1_2))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p31_1_3)
          (.leaf leaf_adv320B1Span3p31_1_4)))
      (.leaf leaf_adv320B1Span3p31_1_5))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B1Span3p31_1_6)
        (.leaf leaf_adv320B1Span3p31_1_7))
      (.leaf leaf_adv320B1Span3p31_1_8))

private theorem support_adv320B1Span3p31_1 : ∀ j, ((model_adv320B1Span3p31_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p31_1_0_valid : leaf_adv320B1Span3p31_1_0.Valid model_adv320B1Span3p31_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span3p31_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_1_valid : leaf_adv320B1Span3p31_1_1.Valid model_adv320B1Span3p31_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p31_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_2_valid : leaf_adv320B1Span3p31_1_2.Valid model_adv320B1Span3p31_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p31_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_3_valid : leaf_adv320B1Span3p31_1_3.Valid model_adv320B1Span3p31_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p31_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_4_valid : leaf_adv320B1Span3p31_1_4.Valid model_adv320B1Span3p31_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p31_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_5_valid : leaf_adv320B1Span3p31_1_5.Valid model_adv320B1Span3p31_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p31_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_6_valid : leaf_adv320B1Span3p31_1_6.Valid model_adv320B1Span3p31_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p31_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_7_valid : leaf_adv320B1Span3p31_1_7.Valid model_adv320B1Span3p31_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p31_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_1_8_valid : leaf_adv320B1Span3p31_1_8.Valid model_adv320B1Span3p31_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p31_1_8 (by decide +kernel)

private theorem valid_adv320B1Span3p31_1 : tree_adv320B1Span3p31_1.Valid model_adv320B1Span3p31_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p31_1_0_valid,leaf_adv320B1Span3p31_1_1_valid⟩,leaf_adv320B1Span3p31_1_2_valid⟩,⟨leaf_adv320B1Span3p31_1_3_valid,leaf_adv320B1Span3p31_1_4_valid⟩⟩,leaf_adv320B1Span3p31_1_5_valid⟩,⟨⟨leaf_adv320B1Span3p31_1_6_valid,leaf_adv320B1Span3p31_1_7_valid⟩,leaf_adv320B1Span3p31_1_8_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p31_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p31_1.orders model_adv320B1Span3p31_1.signs := by
    simpa only [model_adv320B1Span3p31_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p31_1.orders model_adv320B1Span3p31_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p31_1.orders model_adv320B1Span3p31_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p31_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p31_0_0_valid
    · exact cap_adv320B1Span3p31_0_4_valid
    · exact cap_adv320B1Span3p31_0_7_valid
    · exact cap_adv320B1Span3p31_0_2_valid
    · exact cap_adv320B1Span3p31_0_3_valid
    · exact cap_adv320B1Span3p31_0_6_valid
    · exact cap_adv320B1Span3p31_0_1_valid
    · exact cap_adv320B1Span3p31_0_5_valid
  have hExtra : model_adv320B1Span3p31_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p31_1.extra.bound := by
    simp only [model_adv320B1Span3p31_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p31_1.signs i (model_adv320B1Span3p31_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p31_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p31_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p31_1 valid_adv320B1Span3p31_1
private def cap_adv320B1Span3p31_2_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_2_7_valid : cap_adv320B1Span3p31_2_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_2_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_2_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_2_8_valid : cap_adv320B1Span3p31_2_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_2_8) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_2_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_2_9_valid : cap_adv320B1Span3p31_2_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_2_9) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_2_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_2_10_valid : cap_adv320B1Span3p31_2_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_2_10) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_2_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_2_11_valid : cap_adv320B1Span3p31_2_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_2_11) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p31_2_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p31_2_12_valid : cap_adv320B1Span3p31_2_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p31_2_12) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p31_2 : ChartReplay 128 185 13 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 8986592308735232742542682728445527205752348698104921284919436936144785365361502440298355493216389634831392322592277666961495498492230218384459330015831565490652944713547280039253943992147965137414901367689474762351333942573777787699890555484197921527276037351248366105030851995723645887103705939492546316121005125980244278389468499230443711550852549955393557635141762790706035523031058201004397267164560151178506221552371513866661882546409308993056311324993467266396105587681200987811791467694304973456195506457098365798208165150286246807442322954053192473445561613873986926830166980038662287997391528577318701045004711679885640273217435114404147611948760311721517581601782674903652954880680686699015860945218700510116900115048743426702451394316652121605524493303986378077792934579327967601823842382573059228809084553346156087673698008957190969031202183392518056892387698976898879649518214324546552185834762357645590785431952932717641850977131301502457516132632200846477384453118513281888124266485013812217422025845298948981583174296059211478659181148767173556008285872879969766261919429873123102935559107610101547546170826801357612626388593386608864008257437662076012157578554094365803681290621397975622489867531640771831285173469107035506475548364457912325288520789838093181460077629707907146403116860969295588078319892351699086017437391377233177069713461536338100982227223575600996443682075238365231288840310187892728118101176671089407266119243957967439549446407267538160199431528721922430336201634684504020126786582749370506338244195655737395405582928128487739826838143979914220531781909504097488857527544449224726881253239232035816068558005154221211801021003410737203013233911952590584900345982856952032137819113652716516926023966974630123501800833963974705555814108787315514698743134803942256817126707631329581663196414839611095110029804857469065628211045744364952508972590691716122543714375819370470497460185708796832161388897526665999697301642819072827253314632700302170729424540466661939375115433416740959125288612097443838518715161627573529914677097251920999591749504210743684035029173262383062229900990497590084118967673784182441446723859054645682229627076384945342867135559042063068886661706607411830239250275690985107086329721938424727247835239398904810292926403262774122954185118431500170569772414032577793492649437950290906653196119978314324049171755407835047377613662146077875981437410978055385059630450444987086841114191187341737084709756686616392958106631349656045829456406475875771432994627100320583420426510134884783574797252928062373294198184268969732985334287291784431432474552927757031532903544145068300010810034789295112318620781416980977877113835235435388575930415119264143096803624625175343586486783583860005066342711458277029182962345877419192387181633240030023373275148808589370156040746878854262367260269813706575610812179443991079026004653882188192347162356960317102076465452614802524954881300139226917990800691773958467815521814019358826888633765518057116349267615568856380282394021301173687415792579008619550647445799389381050087774317128404271748968188639920079062936773083583071804580850627665768359366208056175847764226397531108520727805594542096831746208713342330371531556693328022167143819149476432803749007015291518653614995004587316909494282739192780884052284023869543770342580482722594734570419108742570963510863783434914646130984439592732582599832464019769983701204322177438949469194483892437664955701202386535973148531667616671525893515003707580207017254119138308524573747973837724465146725729369705704139411561449101448630787192892855302748985491557806267745603104863400910101726911782675940089353063943758215207041483989848427443223049934050786986640765964181670804488885735261221020557477491050101136110664459470351396670262919961799338571035562290891833998401143020651086467660790385089811308406627356080177511468409383522998903498433134942950175770923784772691338624970606549936539519011095703042643448000509196409662760939410663654350957958429378896231093864511219278077349512367245884430299581327699059540060396781447185012324896931439598725451659534633300088873829901089058288766913684538547138871859665734402519337109333168316556230395040464916102179910756051419279445612218989795675363190376577210504285997048953656391007650190633436252361484305377541229607539760512796989063311507485849688421446153435019551724402979859182918405691472478994553245559211967556573916524549679848607086242074924569777589683207551850406964661077415398907036695728436437068757788811977080198945939237143997303641650061836782168032348559474696099049334401614248307685190300682509063595172074755041872878754149776315823707756394628960715935448608042175768928533799838910448199479484446272139462593798202643136105552345803637738933105780508361447693050741913419 j.val
  caps := ![cap_adv320B1Span3p31_0_0,cap_adv320B1Span3p31_0_3,cap_adv320B1Span3p31_0_2,cap_adv320B1Span3p31_0_4,cap_adv320B1Span3p31_0_8,cap_adv320B1Span3p31_0_5,cap_adv320B1Span3p31_0_6,cap_adv320B1Span3p31_2_7,cap_adv320B1Span3p31_2_8,cap_adv320B1Span3p31_2_9,cap_adv320B1Span3p31_2_10,cap_adv320B1Span3p31_2_11,cap_adv320B1Span3p31_2_12]
  extra := asRow 0 0

private def leaf_adv320B1Span3p31_2_0 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 532884688706999392544744343807460718419477060120287136324777429732696549664974688721193783405074555183362670225765684447634573083152108985655028851404051444304451798360036828071856287727088198766480212196981598184637811215626722281167601847730432 (-2028950593034732375733/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_1 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1631726608816049533164906015239972077949560181686004593166577712933218447054065618100829485731037036236785766167585725872645999831759366902550096357448238416308148842224828415050820723240452854722715781058103258263036577210917991562744039305638018 (-123478620095209590771/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_2 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1622209659169790913561244798368947703413716214833880551230585000275983194164106516249586130139887997475556291639495115570051938262388451460688868218086692979131087225250585002722028471097137697689902329806529423269990799218928483611603807227838721 (-502543242692488678701/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_3 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2513986262852749114443074284994265090207218214656911407164614644524931848593753464789446828269553758260062463570765898270333988901753298315866250130177056472234844763918498802636464657135889719005796171474444396422571651213235481514466911220629763 (-992130522489654282741/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_4 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2399895415888126063588849194307900519884618816239844379970298804201251383332263172534643373530203818125549446243338585592326961391512602417818760765781353224807446344790949848723646063007860973729925920642094579875077150024120137123959771609923844 (-2002036804816697453283/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_5 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2768895051679518620972489173849451566494623158861653662484824203229824659071177078109036897865741441204614159626884454598668857267870399303338835376302928480972378729577790672294929343649085693111534158619522888951857512448810791261694037211971712 (-61615415343445250919/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_6 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1979918028349425110631560167157266977018205567766881254047362998815794017941995144708740946123972363998733560724186054432069670744832770884718398021894512777234555091192254872088503802053339957295609792916267655275024367688957528870848534740697344 (-80192492444838703161/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_7 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2996552759490225711984524259699771967407530156316388872258232566030681233943213913195855255149598958776875909241995086962648998066079953600265942491973401936159592417336028605513998145207818939249884520539493164922404723204638640683373263568732419 (-1964502353794108983/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_8 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 738259272770385561408199095344129596266251099270874887898074536846618108126797914382437636160167411600484990849254527491359914006328830775718852356696065777807716438258552821281588183417094426065334559577301237075751070709137882530038682868744448 (-40493894831355099/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_9 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1905602200040106695512057435585713944507062236040443565042054077193294692434020110384618039466870455500088278287273847416322955278106907232575605609470331047539669118734543251046825164181676013171677307170607340440079053276038147536570337749860611 (-508724483699806578657/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_10 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 3025506788879809824801287545261173443836744233298028156841318587027013877135779882704893198899150947672873510748771384943258152364649418029518847761605301010827263540166184784095023987881228531115475131437695299625599871241023671034238939062042886 (-2031151462097550033/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_11 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 708617422063890875652472623248129974769649697391207849666198757296635582146133738451500429195586970643033228595713430927903674246570096703242814958575124863221161113128261388382470949032415479176393760211202892577699923303741042722800380816642177 (-125986630206577012461/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_12 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 3500105972006456185766068924871230588401773682238579598301942003864790815458050522448830743902739439969778894623367696555616219384445743176944499030353000979137257984607863158703832043944075749902178017921413853353396633323086687627035507643613444 (-1007826797099614401/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_13 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 3030858964433313837601922141110469264046902650967067312312947679603148024902157044635181918682422120747983207443093980669226182960367757258137995170598081458320600003749538849724437534637136283811497045763028137065934758575501457262162789695455492 (-2009441746644933003/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_14 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 986699775034084746973874594044512553550955724804576002522701449877179883185686508710877579603420355502868775467708661511625152244458675653147423142822005968435132849076383073075098189125058715872552029545736019835506145054692843896940223242850564 (-1020182821064204786937/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_15 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2925946483053961020819163875911451175311143862779281250377968443875779789085801307704360620207789613611444769972237312589046875057487538772243586207592198387869886601265571579116294988839524942030517795994907081182024740435977157909693274968244358 (-200075217152755497/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_16 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 540803711207054875365575808236222377579813001516844341412145512882885931767584140594158419370206710259393296852830903632227249987590160821917768898831123421064175347130723645921264443074108440776991563480499362679845181606448019714351907171692801 (-2036187732833841518451/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_17 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1968657939914526695936810558768388512495100751713483222585597456734312372656623014015567388832109207398833055639470844695005164366524829900097868642682107638882300054703012651546785751210261175704114385026704023649606671736945907308215525989122307 (-502020210553659411687/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_18 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1708718186292012653894998092344247108203455543087323833583931974934835220413877595245945738417268253579719631400103671876684826726556329400184770692256006976063389207065563374225814621934478156793706691744007183835788871506352468144918286384992516 (-252699141205433939793/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_19 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2900029395628445921849638677050405675011460259944228271739175343727890758814525217059993653407518945065531553050847091211295890720414030463382347829215310865822364736903174106756044841960220875962753811543177170501352220229092333903298217916989955 (-2036313609529259991/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_20 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 3460468298820309817299330486691482669352519204685636345533554094268847288351155422728645003436292573333663601620077010968276360662929005732671524550670826103692327158418687582330072179261626580307509012131946994299170903879049461260647949846938116 (-996413454077763351/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_21 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 3456690816550220608994695732146114445283390094684692365104574171606479270161869067327950973983062388682434688828131026884994607559349426158865002372396712114374772437773873544220845847931026628863631560551502236657331113353443026841414403822420484 (-9953257513232883/2500000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_22 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2973615987999962501444866190619289277043155669643175162339148661649772010958407021886113082918851873816191720446253357997977769528514378445615142811803392885592612509232151176017895359661221100589104987706157052818916007619786944056726356989542915 (-400634501416804587/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_23 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2063255680186430534815281233183316804313340678038949236576123261332948844741440637040006556409936358067091058887839595828420042119198762795482296296959973963911837694115391290513269152766511353430385870068466913679249192376696482355634946426765568 (-1008273670520251959/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_24 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1864259104021956721548022821654821228799346305754089499772493032414733788188898974633706120381613174142020826625174737599667638051703113589780269151310374277113913974434973797913000641565082763496872807131228752797440021012043441267197243535458433 (-200505772235266887/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_25 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2285067154249247384900320258074204447002763168440708856573762052508653956340110621712147681821678916043645873792099055188110409359132888420383304937115514171182112714862544579149564927949197601213700988887600355693888903276216640365872949766619395 (-251589761443408892679/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_26 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2194750435524840736724632158958371571784208007578121242047664741495173796531963005600278459494054205619854003823361639784441445961344835417261744732944854109738525974794917520299734743534111446224998147296316999195011631663131738339460593983127812 (-2025240411389695270599/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_27 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2858909573906072076691275867843422510351748858128616182944346709489100601104563332797114992884049253541353545222406910646267179201948651652270443782937806745647114050967842624585987137020978037213254128253095536696368470442340981629899416556241412 (-2042705036748644937/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_28 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2339721091750513328215081950200145797078489702004513355427665212806308566598543368813097549501180160923927268914227837659027931218159451535144131128538587114526480757071023747780190827928959484567466481086466561379868954524147995103315683474374912 (-1021476326134756251/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_29 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1987146051806941483804669906285078728714065952756008047678127691387347069262269630142415143799322080492209918205334878514964206681220366488803991704558506131621449157463366386812034105852499391990148348705943026116434294866605564726919500344295680 (-253274828390824269/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_30 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2403703659584173042803275526245066180342496411255119285911711381775341574323175567830623798063801840182843052600522176325900090460745598479658180712928251499840222976491777755195268460562791861372638241025273235527565374283797860021024923281948801 (-253726573526546019/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_31 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1979757084360437720092669670434177547982585036791419384649936237533266023121151700755221070553939054759803659567110081308327915354592735910734082399296368019449944419435655456810499221978683788644792994978993707499027709497347093610079155342925953 (-405045608647069377/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_32 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2462229395294049790227618584011023264049091153481408589677818741652260569953484744044891018718615258238430588961470261424733721389326309975187846394539779061923537344861711265252712064532876473043526226975231988688423795586301557574913326724645123 (-407820343102863237/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_33 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2192090653127132041956619971618777225556038295502883025682046477150813659396912514500251838291131850211051264495932586546241412819295913448949918776592897323180099191710372147952726980310395090117371161303860167475368165135747001530508467675222147 (-2017312226915468967/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_34 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2030855693869341552190402550355515487142255573197572264466501056457121061215485898623758797627195105721987398108102965835576583742698113202677090283817399947880537460032569078967912994851863533882554081579293474999667027943481672422930215698170115 (-25134007431111368583/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_35 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 2896506860722688901061244921329232043002565177330525261974159896250401558580009579046309418393655307279028900162533589749395281427227623735703043937535980965481911240846744526643171281228737464270849396847757871306707289341944580207401601364885764 (-1019059661003834547/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_36 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 957876761709333800091289454334464125332472105268435192091143308105956057511472237839445610991670186305011178724346354104928169813434791833330549810881620724665356791196634632477567199703307218183635799623148789395097647408565104165353815237849348 (-1021418788313946667143/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p31_2_37 : ReplayLeaf 185 13 := (decodeReplayLeaf 16 1273062291207895065555347902590569473788392752264074295871258709471516395648928383813684617395123897068750908170615931275912356501427651137324853670394610929215959326743973799219918218239947392486511619714162860291601896648330577422423129781342468 (-2011794149978614002939/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p31_2 : ChartTree 185 13 :=
  .split 1 false
    (.split 2 false
      (.split 0 false
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv320B1Span3p31_2_0)
            (.leaf leaf_adv320B1Span3p31_2_1))
          (.leaf leaf_adv320B1Span3p31_2_2))
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv320B1Span3p31_2_3)
            (.leaf leaf_adv320B1Span3p31_2_4))
          (.leaf leaf_adv320B1Span3p31_2_5)))
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.split 0 false
              (.leaf leaf_adv320B1Span3p31_2_6)
              (.leaf leaf_adv320B1Span3p31_2_7))
            (.split 0 false
              (.leaf leaf_adv320B1Span3p31_2_8)
              (.leaf leaf_adv320B1Span3p31_2_9)))
          (.split 2 true
            (.leaf leaf_adv320B1Span3p31_2_10)
            (.split 0 false
              (.leaf leaf_adv320B1Span3p31_2_11)
              (.split 2 false
                (.leaf leaf_adv320B1Span3p31_2_12)
                (.split 2 true
                  (.leaf leaf_adv320B1Span3p31_2_13)
                  (.leaf leaf_adv320B1Span3p31_2_14))))))
        (.split 2 true
          (.leaf leaf_adv320B1Span3p31_2_15)
          (.split 0 false
            (.leaf leaf_adv320B1Span3p31_2_16)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p31_2_17)
              (.leaf leaf_adv320B1Span3p31_2_18))))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv320B1Span3p31_2_19)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p31_2_20)
          (.leaf leaf_adv320B1Span3p31_2_21)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B1Span3p31_2_22)
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv320B1Span3p31_2_23)
              (.leaf leaf_adv320B1Span3p31_2_24))
            (.split 0 true
              (.leaf leaf_adv320B1Span3p31_2_25)
              (.leaf leaf_adv320B1Span3p31_2_26))))
        (.split 2 true
          (.leaf leaf_adv320B1Span3p31_2_27)
          (.split 0 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_adv320B1Span3p31_2_28)
                (.leaf leaf_adv320B1Span3p31_2_29))
              (.split 2 false
                (.leaf leaf_adv320B1Span3p31_2_30)
                (.leaf leaf_adv320B1Span3p31_2_31)))
            (.split 0 true
              (.split 2 true
                (.leaf leaf_adv320B1Span3p31_2_32)
                (.split 1 false
                  (.leaf leaf_adv320B1Span3p31_2_33)
                  (.leaf leaf_adv320B1Span3p31_2_34)))
              (.split 2 true
                (.leaf leaf_adv320B1Span3p31_2_35)
                (.split 1 false
                  (.leaf leaf_adv320B1Span3p31_2_36)
                  (.leaf leaf_adv320B1Span3p31_2_37))))))))

private def supportIndex_adv320B1Span3p31_2 {n : ℕ} (start : ℕ) (h : start+n≤185)
    (j : Fin n) : Fin 185 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span3p31_2_through64 : ∀ j : Fin 64, ((model_adv320B1Span3p31_2.support (supportIndex_adv320B1Span3p31_2 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p31_2_through128 : ∀ j : Fin 64, ((model_adv320B1Span3p31_2.support (supportIndex_adv320B1Span3p31_2 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p31_2_through185 : ∀ j : Fin 57, ((model_adv320B1Span3p31_2.support (supportIndex_adv320B1Span3p31_2 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p31_2 : ∀ j, ((model_adv320B1Span3p31_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span3p31_2 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span3p31_2_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span3p31_2 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span3p31_2_through128 a
    rwa [hEq] at hValid
  by_cases ht185 : j.val<185
  · let a : Fin 57 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span3p31_2 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span3p31_2_through185 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span3p31_2_0_valid : leaf_adv320B1Span3p31_2_0.Valid model_adv320B1Span3p31_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p31_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_1_valid : leaf_adv320B1Span3p31_2_1.Valid model_adv320B1Span3p31_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p31_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_2_valid : leaf_adv320B1Span3p31_2_2.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p31_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_3_valid : leaf_adv320B1Span3p31_2_3.Valid model_adv320B1Span3p31_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p31_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_4_valid : leaf_adv320B1Span3p31_2_4.Valid model_adv320B1Span3p31_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p31_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_5_valid : leaf_adv320B1Span3p31_2_5.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_adv320B1Span3p31_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_6_valid : leaf_adv320B1Span3p31_2_6.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p31_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_7_valid : leaf_adv320B1Span3p31_2_7.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p31_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_8_valid : leaf_adv320B1Span3p31_2_8.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p31_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_9_valid : leaf_adv320B1Span3p31_2_9.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p31_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_10_valid : leaf_adv320B1Span3p31_2_10.Valid model_adv320B1Span3p31_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) leaf_adv320B1Span3p31_2_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_11_valid : leaf_adv320B1Span3p31_2_11.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p31_2_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_12_valid : leaf_adv320B1Span3p31_2_12.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p31_2_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_13_valid : leaf_adv320B1Span3p31_2_13.Valid model_adv320B1Span3p31_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p31_2_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_14_valid : leaf_adv320B1Span3p31_2_14.Valid model_adv320B1Span3p31_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p31_2_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_15_valid : leaf_adv320B1Span3p31_2_15.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p31_2_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_16_valid : leaf_adv320B1Span3p31_2_16.Valid model_adv320B1Span3p31_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p31_2_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_17_valid : leaf_adv320B1Span3p31_2_17.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p31_2_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_18_valid : leaf_adv320B1Span3p31_2_18.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p31_2_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_19_valid : leaf_adv320B1Span3p31_2_19.Valid model_adv320B1Span3p31_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv320B1Span3p31_2_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_20_valid : leaf_adv320B1Span3p31_2_20.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p31_2_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_21_valid : leaf_adv320B1Span3p31_2_21.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p31_2_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_22_valid : leaf_adv320B1Span3p31_2_22.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv320B1Span3p31_2_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_23_valid : leaf_adv320B1Span3p31_2_23.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p31_2_23 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_24_valid : leaf_adv320B1Span3p31_2_24.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p31_2_24 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_25_valid : leaf_adv320B1Span3p31_2_25.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p31_2_25 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_26_valid : leaf_adv320B1Span3p31_2_26.Valid model_adv320B1Span3p31_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p31_2_26 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_27_valid : leaf_adv320B1Span3p31_2_27.Valid model_adv320B1Span3p31_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p31_2_27 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_28_valid : leaf_adv320B1Span3p31_2_28.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false) leaf_adv320B1Span3p31_2_28 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_29_valid : leaf_adv320B1Span3p31_2_29.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span3p31_2_29 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_30_valid : leaf_adv320B1Span3p31_2_30.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true).bisect 2 false false) leaf_adv320B1Span3p31_2_30 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_31_valid : leaf_adv320B1Span3p31_2_31.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true).bisect 2 false true) leaf_adv320B1Span3p31_2_31 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_32_valid : leaf_adv320B1Span3p31_2_32.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false) leaf_adv320B1Span3p31_2_32 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_33_valid : leaf_adv320B1Span3p31_2_33.Valid model_adv320B1Span3p31_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p31_2_33 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_34_valid : leaf_adv320B1Span3p31_2_34.Valid model_adv320B1Span3p31_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_adv320B1Span3p31_2_34 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_35_valid : leaf_adv320B1Span3p31_2_35.Valid model_adv320B1Span3p31_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv320B1Span3p31_2_35 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_36_valid : leaf_adv320B1Span3p31_2_36.Valid model_adv320B1Span3p31_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p31_2_36 (by decide +kernel)
private theorem leaf_adv320B1Span3p31_2_37_valid : leaf_adv320B1Span3p31_2_37.Valid model_adv320B1Span3p31_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true) leaf_adv320B1Span3p31_2_37 (by decide +kernel)

private theorem valid_adv320B1Span3p31_2 : tree_adv320B1Span3p31_2.Valid model_adv320B1Span3p31_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p31_2_0_valid,leaf_adv320B1Span3p31_2_1_valid⟩,leaf_adv320B1Span3p31_2_2_valid⟩,⟨⟨leaf_adv320B1Span3p31_2_3_valid,leaf_adv320B1Span3p31_2_4_valid⟩,leaf_adv320B1Span3p31_2_5_valid⟩⟩,⟨⟨⟨⟨leaf_adv320B1Span3p31_2_6_valid,leaf_adv320B1Span3p31_2_7_valid⟩,⟨leaf_adv320B1Span3p31_2_8_valid,leaf_adv320B1Span3p31_2_9_valid⟩⟩,⟨leaf_adv320B1Span3p31_2_10_valid,⟨leaf_adv320B1Span3p31_2_11_valid,⟨leaf_adv320B1Span3p31_2_12_valid,⟨leaf_adv320B1Span3p31_2_13_valid,leaf_adv320B1Span3p31_2_14_valid⟩⟩⟩⟩⟩,⟨leaf_adv320B1Span3p31_2_15_valid,⟨leaf_adv320B1Span3p31_2_16_valid,⟨leaf_adv320B1Span3p31_2_17_valid,leaf_adv320B1Span3p31_2_18_valid⟩⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p31_2_19_valid,⟨leaf_adv320B1Span3p31_2_20_valid,leaf_adv320B1Span3p31_2_21_valid⟩⟩,⟨⟨leaf_adv320B1Span3p31_2_22_valid,⟨⟨leaf_adv320B1Span3p31_2_23_valid,leaf_adv320B1Span3p31_2_24_valid⟩,⟨leaf_adv320B1Span3p31_2_25_valid,leaf_adv320B1Span3p31_2_26_valid⟩⟩⟩,⟨leaf_adv320B1Span3p31_2_27_valid,⟨⟨⟨leaf_adv320B1Span3p31_2_28_valid,leaf_adv320B1Span3p31_2_29_valid⟩,⟨leaf_adv320B1Span3p31_2_30_valid,leaf_adv320B1Span3p31_2_31_valid⟩⟩,⟨⟨leaf_adv320B1Span3p31_2_32_valid,⟨leaf_adv320B1Span3p31_2_33_valid,leaf_adv320B1Span3p31_2_34_valid⟩⟩,⟨leaf_adv320B1Span3p31_2_35_valid,⟨leaf_adv320B1Span3p31_2_36_valid,leaf_adv320B1Span3p31_2_37_valid⟩⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p31_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p31_2.orders model_adv320B1Span3p31_2.signs := by
    simpa only [model_adv320B1Span3p31_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p31_2.orders model_adv320B1Span3p31_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p31_2.orders model_adv320B1Span3p31_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p31_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p31_0_0_valid
    · exact cap_adv320B1Span3p31_0_3_valid
    · exact cap_adv320B1Span3p31_0_2_valid
    · exact cap_adv320B1Span3p31_0_4_valid
    · exact cap_adv320B1Span3p31_0_8_valid
    · exact cap_adv320B1Span3p31_0_5_valid
    · exact cap_adv320B1Span3p31_0_6_valid
    · exact cap_adv320B1Span3p31_2_7_valid
    · exact cap_adv320B1Span3p31_2_8_valid
    · exact cap_adv320B1Span3p31_2_9_valid
    · exact cap_adv320B1Span3p31_2_10_valid
    · exact cap_adv320B1Span3p31_2_11_valid
    · exact cap_adv320B1Span3p31_2_12_valid
  have hExtra : model_adv320B1Span3p31_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p31_2.extra.bound := by
    simp only [model_adv320B1Span3p31_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p31_2.signs i (model_adv320B1Span3p31_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p31_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p31_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p31_2 valid_adv320B1Span3p31_2

private def model_adv320B1Span3p31_3 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 554874219724301782881458754599293814237418895003105 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p31_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 764587717065082279772278910953128729517676724696952776007316967220624250162964843029293970560295333286680874421037380637686989523387192472145696653767233861682398908164353830232372190374582257508660911012434652575598050975754833920 (-1019240010807951604347/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p31_3 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p31_3_0

private theorem support_adv320B1Span3p31_3 : ∀ j, ((model_adv320B1Span3p31_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p31_3_0_valid : leaf_adv320B1Span3p31_3_0.Valid model_adv320B1Span3p31_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p31_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p31_3 : tree_adv320B1Span3p31_3.Valid model_adv320B1Span3p31_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p31_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p31_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p31_3.orders model_adv320B1Span3p31_3.signs := by
    simpa only [model_adv320B1Span3p31_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p31_3.orders model_adv320B1Span3p31_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p31_3.orders model_adv320B1Span3p31_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p31_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p31_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p31_3.extra.bound := by
    simp only [model_adv320B1Span3p31_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p31_3.signs i (model_adv320B1Span3p31_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p31_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p31_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p31_3 valid_adv320B1Span3p31_3

private def model_adv320B1Span3p31_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 554874219724301782881458754599293814237418895003105 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p31_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 764587717065082279772278910953128729517676724696952776007316967753926180267722685307198049214892309256960584724781891838535621822926879062362742559410961508794181147863065293431442394314153579587620891587127636919392455551177543680 (-1019240013212064920037/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p31_4 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p31_4_0

private theorem support_adv320B1Span3p31_4 : ∀ j, ((model_adv320B1Span3p31_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p31_4_0_valid : leaf_adv320B1Span3p31_4_0.Valid model_adv320B1Span3p31_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p31_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p31_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p31_4 : tree_adv320B1Span3p31_4.Valid model_adv320B1Span3p31_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p31_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p31_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p31_4.orders model_adv320B1Span3p31_4.signs := by
    simpa only [model_adv320B1Span3p31_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p31_4.orders model_adv320B1Span3p31_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p31_4.orders model_adv320B1Span3p31_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p31_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p31_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p31_4.extra.bound := by
    simp only [model_adv320B1Span3p31_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p31_4.signs i (model_adv320B1Span3p31_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p31_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p31_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p31_4 valid_adv320B1Span3p31_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p31_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p31_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p31_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p31_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p31_4 p ha hb X h

#print axioms solution
