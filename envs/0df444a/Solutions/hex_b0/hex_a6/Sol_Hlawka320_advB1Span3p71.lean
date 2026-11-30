-- Prove2me | solution 1 for Hlawka320.advB1Span3p71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:35:54.919919+00:00
-- url     : https://prove2.me/submissions/abdbd523-7e07-48ed-954d-d06205973e7d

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
private def cap_adv320B1Span3p71_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_0_0_valid : cap_adv320B1Span3p71_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_0_1_valid : cap_adv320B1Span3p71_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_0_2_valid : cap_adv320B1Span3p71_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_0_3_valid : cap_adv320B1Span3p71_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_0_4_valid : cap_adv320B1Span3p71_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p71_0 : ChartReplay 128 24 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1014843442895755110319451435468937775572947939288837252396354137784888037589575469615625229621252438765560155737034066888991226093597828201196514860428907198052184318453860462443224269768869741562295440007644118233472597585197100447545518305955799429550512805552502402094933660865376209158327219485364245280273941098667380827967242939245744862052248129190742191556723122656641635220824883780762156607946297522429427488151262443117932661616878044474871999252715253145945939496243661133884892466794620941988672272579782574643831078457723882020836428632902833118238257569934158295326260396051224231340667160517291847649654285 j.val
  caps := ![cap_adv320B1Span3p71_0_0,cap_adv320B1Span3p71_0_1,cap_adv320B1Span3p71_0_2,cap_adv320B1Span3p71_0_3,cap_adv320B1Span3p71_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_0_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3359665554367710385772464440983004552913100423972473868038187713485135219014917939613554435497543698475630860243517563606545960060329336966643172299626152384161080851202826680617543247240590450769806814119339535036176195783011116868409190871572609 (-1935178830386982453/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_0_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3349145954144968708575401479869065071851976408609216629939243334707717697701653871716599308796320114188183990313638975996900364968309089808635343990884173084042468643872173411696722382168757012401947190795226015596811496427959647957259350175907970 (-2027599709366745895827/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_0_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 2290012216265306326808720117511881924611803404861340008504840075643945992020089324059333009512188562459548268961252054482349854939178120641866219470451322873865188926065523439649422617147711088064892428573330773853036674657333423003403264814043266 (-394170286828225983/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_0_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 1564087077863789153471059239118197885221613091833053276259245842062439274615923756020888520509016827167370253235651651240105038326427776533819317352531436012010717372252165665235577369922241860222879101847241123840979213830931113016712796246384769 (-30887343992992163451/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_0_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 2191608107676414685040694875095866853153655273508142140645558876315393437438167603970203652250307835204616339583396872085643341455115606197755503944705112402314237172161304119974281739362505015718536525250258157384971862988453231282735315358789761 (-127397296307550787791/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_0 : ChartTree 24 5 :=
  .split 1 false
    (.leaf leaf_adv320B1Span3p71_0_0)
    (.split 2 false
      (.leaf leaf_adv320B1Span3p71_0_1)
      (.split 2 true
        (.leaf leaf_adv320B1Span3p71_0_2)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p71_0_3)
          (.leaf leaf_adv320B1Span3p71_0_4))))

private theorem support_adv320B1Span3p71_0 : ∀ j, ((model_adv320B1Span3p71_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_0_0_valid : leaf_adv320B1Span3p71_0_0.Valid model_adv320B1Span3p71_0 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv320B1Span3p71_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_0_1_valid : leaf_adv320B1Span3p71_0_1.Valid model_adv320B1Span3p71_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p71_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_0_2_valid : leaf_adv320B1Span3p71_0_2.Valid model_adv320B1Span3p71_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p71_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_0_3_valid : leaf_adv320B1Span3p71_0_3.Valid model_adv320B1Span3p71_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p71_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_0_4_valid : leaf_adv320B1Span3p71_0_4.Valid model_adv320B1Span3p71_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p71_0_4 (by decide +kernel)

private theorem valid_adv320B1Span3p71_0 : tree_adv320B1Span3p71_0.Valid model_adv320B1Span3p71_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B1Span3p71_0_0_valid,⟨leaf_adv320B1Span3p71_0_1_valid,⟨leaf_adv320B1Span3p71_0_2_valid,⟨leaf_adv320B1Span3p71_0_3_valid,leaf_adv320B1Span3p71_0_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p71_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_0.orders model_adv320B1Span3p71_0.signs := by
    simpa only [model_adv320B1Span3p71_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_0.orders model_adv320B1Span3p71_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_0.orders model_adv320B1Span3p71_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p71_0_0_valid
    · exact cap_adv320B1Span3p71_0_1_valid
    · exact cap_adv320B1Span3p71_0_2_valid
    · exact cap_adv320B1Span3p71_0_3_valid
    · exact cap_adv320B1Span3p71_0_4_valid
  have hExtra : model_adv320B1Span3p71_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_0.extra.bound := by
    simp only [model_adv320B1Span3p71_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_0.signs i (model_adv320B1Span3p71_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_0 valid_adv320B1Span3p71_0

private def model_adv320B1Span3p71_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 175204799074349348629481728734763096114915306955247861677685154885204325707968 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 634984159494515118244077327302412594234306415407000489649304974642394046410209410060459151037768229652630614527378299699006559642922456648184299787210864684736434398746600764700663907492281450250262143147758698220146803408425324544 (-408549454395693452733/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_1 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_1_0

private theorem support_adv320B1Span3p71_1 : ∀ j, ((model_adv320B1Span3p71_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_1_0_valid : leaf_adv320B1Span3p71_1_0.Valid model_adv320B1Span3p71_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_1_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_1 : tree_adv320B1Span3p71_1.Valid model_adv320B1Span3p71_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_1_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_1.orders model_adv320B1Span3p71_1.signs := by
    simpa only [model_adv320B1Span3p71_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_1.orders model_adv320B1Span3p71_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_1.orders model_adv320B1Span3p71_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_1.extra.bound := by
    simp only [model_adv320B1Span3p71_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_1.signs i (model_adv320B1Span3p71_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_1 valid_adv320B1Span3p71_1

private def model_adv320B1Span3p71_2 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2039983157577465400417899219015936242874437937540072960258689579866592015922590409111429684220494868396 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_2_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2911611293900524447245454946411781465197095857980525626068141777807988137419593987725353813664158820250345932761371825561217776348774104362338976268437477585192951903159199737747650862835568311957156280344421361551044540053033210189159659657293824 (-249726573716863560207/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_2 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p71_2_0

private theorem support_adv320B1Span3p71_2 : ∀ j, ((model_adv320B1Span3p71_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_2_0_valid : leaf_adv320B1Span3p71_2_0.Valid model_adv320B1Span3p71_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_2_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_2 : tree_adv320B1Span3p71_2.Valid model_adv320B1Span3p71_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_2_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_2.orders model_adv320B1Span3p71_2.signs := by
    simpa only [model_adv320B1Span3p71_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_2.orders model_adv320B1Span3p71_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_2.orders model_adv320B1Span3p71_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_2.extra.bound := by
    simp only [model_adv320B1Span3p71_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_2.signs i (model_adv320B1Span3p71_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_2 valid_adv320B1Span3p71_2

private def model_adv320B1Span3p71_3 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_3_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 747193326620085722656370205396983144354851084966226889129792727697884991402130499592170445084099624775355843987235233743212992373191354629969324933203325053072864715622657364184378545281938246957299685741938221186646680392612040738 (-1937882623199600190639/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_3 : ChartTree 1 0 :=
  .leaf leaf_adv320B1Span3p71_3_0

private theorem support_adv320B1Span3p71_3 : ∀ j, ((model_adv320B1Span3p71_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_3_0_valid : leaf_adv320B1Span3p71_3_0.Valid model_adv320B1Span3p71_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_3 : tree_adv320B1Span3p71_3.Valid model_adv320B1Span3p71_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_3.orders model_adv320B1Span3p71_3.signs := by
    simpa only [model_adv320B1Span3p71_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_3.orders model_adv320B1Span3p71_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_3.orders model_adv320B1Span3p71_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_3.extra.bound := by
    simp only [model_adv320B1Span3p71_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_3.signs i (model_adv320B1Span3p71_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_3 valid_adv320B1Span3p71_3

private def model_adv320B1Span3p71_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 159625478758988846121435379433669673246103668264253536657331602645860812707944287424171478686339477824093026978147628439871921006735030233306801668607479121833281231241766920268466017881890115741860330826084590182443 (-58264830392915650617/15625000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_4 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_4_0

private theorem support_adv320B1Span3p71_4 : ∀ j, ((model_adv320B1Span3p71_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_4_0_valid : leaf_adv320B1Span3p71_4_0.Valid model_adv320B1Span3p71_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_4 : tree_adv320B1Span3p71_4.Valid model_adv320B1Span3p71_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_4.orders model_adv320B1Span3p71_4.signs := by
    simpa only [model_adv320B1Span3p71_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_4.orders model_adv320B1Span3p71_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_4.orders model_adv320B1Span3p71_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_4.extra.bound := by
    simp only [model_adv320B1Span3p71_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_4.signs i (model_adv320B1Span3p71_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_4 valid_adv320B1Span3p71_4

private def model_adv320B1Span3p71_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 70064661289333648898185302919544583103069138663737875002223893308415105945272 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3142098792430048128665827408571263055072312429249260538910712674372180021259385507464361595040833274484046371435733516459556715145999434407446784530156023402915510363641100293537431241000021274725002177263790083878055054921103039503903571103371298 (-59879183508091031151/15625000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_5 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_5_0

private theorem support_adv320B1Span3p71_5 : ∀ j, ((model_adv320B1Span3p71_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_5_0_valid : leaf_adv320B1Span3p71_5_0.Valid model_adv320B1Span3p71_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_5_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_5 : tree_adv320B1Span3p71_5.Valid model_adv320B1Span3p71_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_5_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_5.orders model_adv320B1Span3p71_5.signs := by
    simpa only [model_adv320B1Span3p71_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_5.orders model_adv320B1Span3p71_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_5.orders model_adv320B1Span3p71_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_5.extra.bound := by
    simp only [model_adv320B1Span3p71_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_5.signs i (model_adv320B1Span3p71_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_5 valid_adv320B1Span3p71_5

private def model_adv320B1Span3p71_6 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 36399959249752391311043400401463431947943020661137950739328258024374470431326309000897189332718974167437189241612742615087259853369311299911102265780935152 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_6_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 2836950526078961757968941097853954083562175940161334087479175395967348711766642475704375213086490567973810354054394682239903541915557291828317036182813705129572356942053181331957829200249518303421695088926488830763678032904847047086995147168452642 (-509577192162271541991/125000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_6 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p71_6_0

private theorem support_adv320B1Span3p71_6 : ∀ j, ((model_adv320B1Span3p71_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_6_0_valid : leaf_adv320B1Span3p71_6_0.Valid model_adv320B1Span3p71_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_6_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_6 : tree_adv320B1Span3p71_6.Valid model_adv320B1Span3p71_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_6_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_6.orders model_adv320B1Span3p71_6.signs := by
    simpa only [model_adv320B1Span3p71_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_6.orders model_adv320B1Span3p71_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_6.orders model_adv320B1Span3p71_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_6.extra.bound := by
    simp only [model_adv320B1Span3p71_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_6.signs i (model_adv320B1Span3p71_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_6 valid_adv320B1Span3p71_6
private def cap_adv320B1Span3p71_7_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_7_4_valid : cap_adv320B1Span3p71_7_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_7_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_7_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_7_5_valid : cap_adv320B1Span3p71_7_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_7_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_7_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_7_6_valid : cap_adv320B1Span3p71_7_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_7_6) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_7_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_7_7_valid : cap_adv320B1Span3p71_7_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_7_7) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_7_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_7_8_valid : cap_adv320B1Span3p71_7_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_7_8) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p71_7_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p71_7_9_valid : cap_adv320B1Span3p71_7_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p71_7_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p71_7 : ChartReplay 128 35 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 227871139500021382309357113126450077555808472853555415537868363729958622452573059882512120035211797559820462170835588385433676387401716805091569901241730315756826436401642270220859970608951924664162647224478272032094892076249071948560607317467467942661043528562781390174610557961944161656835096540334395371120407314761472489923281929467172986680722879433189662015379043708836490119030340161436206314890010692651998080478882078447653449040630753747188242902671562007321606407798009945541205323252933457406283136604330218640952232332351684126329625229185076960102342306332598052782492073507869742164311895554882045840880612934922559213672909739103524310054548321179215732015891225961577463140961187376173312465205374063351407774421907705166125577563709787234017689669181506197729499591201601448407306208007428694046020003756026573386143391963768202968450490912214293926263183814741345426986996357971206459729 j.val
  caps := ![cap_adv320B1Span3p71_0_0,cap_adv320B1Span3p71_0_1,cap_adv320B1Span3p71_0_3,cap_adv320B1Span3p71_0_4,cap_adv320B1Span3p71_7_4,cap_adv320B1Span3p71_7_5,cap_adv320B1Span3p71_7_6,cap_adv320B1Span3p71_7_7,cap_adv320B1Span3p71_7_8,cap_adv320B1Span3p71_7_9]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_7_0 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 3441925905122902139499423337481430447910396950110962182576592133715319054244456355054302235178251622396591230533940317412754247924577699129215383533641205679559057019593818235582915961908001395597263038272499688201920198550271930475774315956138114 (-406249467122087895351/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_1 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 3399910095008041775918275136051219846383797922425539231673340446487144989107458249202520047129465926797356467135530119271283899807502103681480563204139966349465343736565681546268013979658156033360602211178787634013891838344303197799570321863987329 (-1957952474294893671/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_2 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 1989595062435936164879996530991091915987191630139265481318127168322117253972449590562242046999944974777375651483301437726857434420040289578339817532775061476502041046293908598571279682922560778558757579292476880880989434058879554568718601994293378 (-2042456814094933660923/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_3 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 1844577183123674248542528220959228086225713582837769898432996111514052807575249886762942328919407063397252718711885221868958364984931925146098506900981106742375291250596091821242579759648088776620852237971182017231056446438157232415639578784104578 (-9986946346330845789/2500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_4 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 3299443902955782800998237251544599993452879993703732956354128166318133271143150851156383353328430257437010428504773879861447797247621870516586669907838450133790374431093434910140214364395961993824690517628356600102785360346327641126356809762267265 (-249975224955729177063/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_5 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 2197379404402730490562223876465306772932884619091265440358156322773680781597321066681192615666269481704725403164282091208083512292715404591860638142351394084813269475399707000799389458467358492756837411056224478734836659821768512988413417176961153 (-1001419661047752103191/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_6 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 2634796488798932183298192902173868104156663682169752218961889225572909490334906040942243187501129968566828807178076349354795489944118585587149111586356872011309744930781344934701114244487253808820004664667353390094114689353656825300104894991077506 (-399024512472178702719/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_7 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 972427853876966225928288610768790698673248823687676767739742684558735794928331233411870184603490890312721901465485814105811515103327595003631523280058670409441489787139810476339602747759938612602603495032145338419868767516245188110812162780659842 (-2032078949564492290599/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_8 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 295792105130806473595616026451019835754905762241624921229243522101479369496438166679959868646610739755639725872256436545479318972073543244659182606556432862135973523585093597939562487197688346840486811662908942317056643394314023042952423504220289 (-62535307877606163/15625000000000000:ℚ) true)
private def leaf_adv320B1Span3p71_7_9 : ReplayLeaf 35 10 := (decodeReplayLeaf 16 1952063257604806188855750037051072844700905555711221649120039505260016961069588489603521742715230560937039823397309188022211598993068744033336031995044183296522412183482903481701927890602360655194945377265686353064287873909768344180413832783728769 (-48976423431032505021/12500000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_7 : ChartTree 35 10 :=
  .split 2 false
    (.leaf leaf_adv320B1Span3p71_7_0)
    (.split 1 false
      (.leaf leaf_adv320B1Span3p71_7_1)
      (.split 2 true
        (.leaf leaf_adv320B1Span3p71_7_2)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p71_7_3)
          (.split 0 true
            (.split 1 false
              (.leaf leaf_adv320B1Span3p71_7_4)
              (.split 0 false
                (.leaf leaf_adv320B1Span3p71_7_5)
                (.split 2 false
                  (.leaf leaf_adv320B1Span3p71_7_6)
                  (.split 2 true
                    (.leaf leaf_adv320B1Span3p71_7_7)
                    (.leaf leaf_adv320B1Span3p71_7_8)))))
            (.leaf leaf_adv320B1Span3p71_7_9)))))

private theorem support_adv320B1Span3p71_7 : ∀ j, ((model_adv320B1Span3p71_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_7_0_valid : leaf_adv320B1Span3p71_7_0.Valid model_adv320B1Span3p71_7 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B1Span3p71_7_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_1_valid : leaf_adv320B1Span3p71_7_1.Valid model_adv320B1Span3p71_7 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span3p71_7_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_2_valid : leaf_adv320B1Span3p71_7_2.Valid model_adv320B1Span3p71_7 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p71_7_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_3_valid : leaf_adv320B1Span3p71_7_3.Valid model_adv320B1Span3p71_7 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p71_7_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_4_valid : leaf_adv320B1Span3p71_7_4.Valid model_adv320B1Span3p71_7 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p71_7_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_5_valid : leaf_adv320B1Span3p71_7_5.Valid model_adv320B1Span3p71_7 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p71_7_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_6_valid : leaf_adv320B1Span3p71_7_6.Valid model_adv320B1Span3p71_7 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p71_7_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_7_valid : leaf_adv320B1Span3p71_7_7.Valid model_adv320B1Span3p71_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p71_7_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_8_valid : leaf_adv320B1Span3p71_7_8.Valid model_adv320B1Span3p71_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p71_7_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p71_7_9_valid : leaf_adv320B1Span3p71_7_9.Valid model_adv320B1Span3p71_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p71_7_9 (by decide +kernel)

private theorem valid_adv320B1Span3p71_7 : tree_adv320B1Span3p71_7.Valid model_adv320B1Span3p71_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B1Span3p71_7_0_valid,⟨leaf_adv320B1Span3p71_7_1_valid,⟨leaf_adv320B1Span3p71_7_2_valid,⟨leaf_adv320B1Span3p71_7_3_valid,⟨⟨leaf_adv320B1Span3p71_7_4_valid,⟨leaf_adv320B1Span3p71_7_5_valid,⟨leaf_adv320B1Span3p71_7_6_valid,⟨leaf_adv320B1Span3p71_7_7_valid,leaf_adv320B1Span3p71_7_8_valid⟩⟩⟩⟩,leaf_adv320B1Span3p71_7_9_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p71_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_7.orders model_adv320B1Span3p71_7.signs := by
    simpa only [model_adv320B1Span3p71_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_7.orders model_adv320B1Span3p71_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_7.orders model_adv320B1Span3p71_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p71_0_0_valid
    · exact cap_adv320B1Span3p71_0_1_valid
    · exact cap_adv320B1Span3p71_0_3_valid
    · exact cap_adv320B1Span3p71_0_4_valid
    · exact cap_adv320B1Span3p71_7_4_valid
    · exact cap_adv320B1Span3p71_7_5_valid
    · exact cap_adv320B1Span3p71_7_6_valid
    · exact cap_adv320B1Span3p71_7_7_valid
    · exact cap_adv320B1Span3p71_7_8_valid
    · exact cap_adv320B1Span3p71_7_9_valid
  have hExtra : model_adv320B1Span3p71_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_7.extra.bound := by
    simp only [model_adv320B1Span3p71_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_7.signs i (model_adv320B1Span3p71_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_7 valid_adv320B1Span3p71_7

private def model_adv320B1Span3p71_8 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3239297318800088582029125418633101932625820828480568886911417122374134247968858922988336597133385523570412781005024874550160654008594140235489979450984365818855209676632504408135958653344153789344958480039313551024044208566189102216554834877108258 (-253740224958897796281/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_8 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_8_0

private theorem support_adv320B1Span3p71_8 : ∀ j, ((model_adv320B1Span3p71_8.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_8_0_valid : leaf_adv320B1Span3p71_8_0.Valid model_adv320B1Span3p71_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_8_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_8 : tree_adv320B1Span3p71_8.Valid model_adv320B1Span3p71_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_8_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_8 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_8.orders model_adv320B1Span3p71_8.signs := by
    simpa only [model_adv320B1Span3p71_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_8.orders model_adv320B1Span3p71_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_8.orders model_adv320B1Span3p71_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_8.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_8.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_8.extra.bound := by
    simp only [model_adv320B1Span3p71_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_8.signs i (model_adv320B1Span3p71_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_8 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_8 valid_adv320B1Span3p71_8

private def model_adv320B1Span3p71_9 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 750159245066191831278152504160695482934900097898643243707877617194625978967537349008026166108281980783318328313872309764956540509477199070953574763311668379290546434957580103285004809827241928482448282080864489020381997383790719010 (-121598428080477508569/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_9 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_9_0

private theorem support_adv320B1Span3p71_9 : ∀ j, ((model_adv320B1Span3p71_9.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_9_0_valid : leaf_adv320B1Span3p71_9_0.Valid model_adv320B1Span3p71_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_9_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_9 : tree_adv320B1Span3p71_9.Valid model_adv320B1Span3p71_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_9_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_9 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_9.orders model_adv320B1Span3p71_9.signs := by
    simpa only [model_adv320B1Span3p71_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_9.orders model_adv320B1Span3p71_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_9.orders model_adv320B1Span3p71_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_9.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_9.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_9.extra.bound := by
    simp only [model_adv320B1Span3p71_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_9.signs i (model_adv320B1Span3p71_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_9 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_9 valid_adv320B1Span3p71_9

private def model_adv320B1Span3p71_10 : ChartReplay 128 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 528280083570709732954671223255806585607833921590209306335042780431687008078578817020017330643530506411829483075623489537334352010153025367186450150080376945718432428520770000477258154619898091446763319689185 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_10_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 2388104673320254498165311313261582226738419111390021635210603668376590140497972888583702882687673803857072931493999925464168703042660934527266243791923221450833766312932970746526233787626603570392293270610844302179426672726873891619333697512275968 (-63808604294179233261/15625000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_10 : ChartTree 8 0 :=
  .leaf leaf_adv320B1Span3p71_10_0

private theorem support_adv320B1Span3p71_10 : ∀ j, ((model_adv320B1Span3p71_10.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_10_0_valid : leaf_adv320B1Span3p71_10_0.Valid model_adv320B1Span3p71_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_10_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_10 : tree_adv320B1Span3p71_10.Valid model_adv320B1Span3p71_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_10_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_10 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_10.orders model_adv320B1Span3p71_10.signs := by
    simpa only [model_adv320B1Span3p71_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_10.orders model_adv320B1Span3p71_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_10.orders model_adv320B1Span3p71_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_10.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_10.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_10.extra.bound := by
    simp only [model_adv320B1Span3p71_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_10.signs i (model_adv320B1Span3p71_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_10 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_10 valid_adv320B1Span3p71_10

private def model_adv320B1Span3p71_11 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 172586830155846905841760271699314444285901809656445573166690046607647704100044 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_11_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2535680830138644643910783678558903136039813992198186719103633041024627156533722122168096654712155038373193540529916033707375272120035083364487567877747166759245172309694785125767640420451233960462248615863867489299603735440808865145041749489410048 (-400670716851411870651/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_11 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_11_0

private theorem support_adv320B1Span3p71_11 : ∀ j, ((model_adv320B1Span3p71_11.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_11_0_valid : leaf_adv320B1Span3p71_11_0.Valid model_adv320B1Span3p71_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_11_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_11 : tree_adv320B1Span3p71_11.Valid model_adv320B1Span3p71_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_11_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_11 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_11.orders model_adv320B1Span3p71_11.signs := by
    simpa only [model_adv320B1Span3p71_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_11.orders model_adv320B1Span3p71_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_11.orders model_adv320B1Span3p71_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_11.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_11.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_11.extra.bound := by
    simp only [model_adv320B1Span3p71_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_11.signs i (model_adv320B1Span3p71_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_11 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_11 valid_adv320B1Span3p71_11

private def model_adv320B1Span3p71_12 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 10938038244674690101022706438593936145171752109336389889325335717507706188811931806710767680783105814192 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_12_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3484451583919495662626944060725099809155932153868385635865778799827152685508208327413412365786531058841042351400323068731967731492138376332310540681309498156760975245676449195332445574936529522461267876601892947196493985615335932669709103656402978 (-2006638489162054997049/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_12 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p71_12_0

private theorem support_adv320B1Span3p71_12 : ∀ j, ((model_adv320B1Span3p71_12.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_12_0_valid : leaf_adv320B1Span3p71_12_0.Valid model_adv320B1Span3p71_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_12_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_12 : tree_adv320B1Span3p71_12.Valid model_adv320B1Span3p71_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_12_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_12 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_12.orders model_adv320B1Span3p71_12.signs := by
    simpa only [model_adv320B1Span3p71_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_12.orders model_adv320B1Span3p71_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_12.orders model_adv320B1Span3p71_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_12.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_12.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_12.extra.bound := by
    simp only [model_adv320B1Span3p71_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_12.signs i (model_adv320B1Span3p71_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_12 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_12 valid_adv320B1Span3p71_12

private def model_adv320B1Span3p71_13 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 846289718394848610443460024949933058119215792047401102835388228039595092411488023392694536185783571831510374520940289076658627816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_13_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3513090471486332230801740202458599767756775759731381485743614227928494742292062479055121244931198184043687371272367045834896137989301944794546689080829687202373947720193854385573709505989603283926637687982049039684629404620983498274740495048802338 (-202313114941229304441/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_13 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p71_13_0

private theorem support_adv320B1Span3p71_13 : ∀ j, ((model_adv320B1Span3p71_13.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_13_0_valid : leaf_adv320B1Span3p71_13_0.Valid model_adv320B1Span3p71_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_13_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_13 : tree_adv320B1Span3p71_13.Valid model_adv320B1Span3p71_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_13_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_13 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_13.orders model_adv320B1Span3p71_13.signs := by
    simpa only [model_adv320B1Span3p71_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_13.orders model_adv320B1Span3p71_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_13.orders model_adv320B1Span3p71_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_13.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_13.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_13.extra.bound := by
    simp only [model_adv320B1Span3p71_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_13.signs i (model_adv320B1Span3p71_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_13 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_13 valid_adv320B1Span3p71_13

private def model_adv320B1Span3p71_14 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3267700403497155909395290795969250529101815455638476651634419191945008436267380845174140064660779012468190695796854050936502697970772434018107959672677077718935878246956161978902814753264864013114824025638302293470068466001171174089856662471528482 (-1881815023147114130403/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_14 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_14_0

private theorem support_adv320B1Span3p71_14 : ∀ j, ((model_adv320B1Span3p71_14.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_14_0_valid : leaf_adv320B1Span3p71_14_0.Valid model_adv320B1Span3p71_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_14_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_14 : tree_adv320B1Span3p71_14.Valid model_adv320B1Span3p71_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_14_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_14 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_14.orders model_adv320B1Span3p71_14.signs := by
    simpa only [model_adv320B1Span3p71_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_14.orders model_adv320B1Span3p71_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_14.orders model_adv320B1Span3p71_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_14.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_14.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_14.extra.bound := by
    simp only [model_adv320B1Span3p71_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_14.signs i (model_adv320B1Span3p71_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_14 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_14 valid_adv320B1Span3p71_14

private def model_adv320B1Span3p71_15 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3260621160111673288457143117425976420281098534962892244286076104400597722793313453381606979919305189901708112238905411679585736219324524834153296324907174146889926168569438218906203976035328048740299438048781985911495356236126284309657763590299682 (-117358640288148166947/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_15 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_15_0

private theorem support_adv320B1Span3p71_15 : ∀ j, ((model_adv320B1Span3p71_15.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_15_0_valid : leaf_adv320B1Span3p71_15_0.Valid model_adv320B1Span3p71_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_15_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_15 : tree_adv320B1Span3p71_15.Valid model_adv320B1Span3p71_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_15_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_15 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_15.orders model_adv320B1Span3p71_15.signs := by
    simpa only [model_adv320B1Span3p71_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_15.orders model_adv320B1Span3p71_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_15.orders model_adv320B1Span3p71_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_15.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_15.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_15.extra.bound := by
    simp only [model_adv320B1Span3p71_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_15.signs i (model_adv320B1Span3p71_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_15 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_15 valid_adv320B1Span3p71_15

private def model_adv320B1Span3p71_16 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3341264230850647713942545496849577303589402222179273674636272519439354854757094742793690852341072102210905167489246568918747644088328242741116523938056060883845520366247796136717194713569156724942400003322125868722652823217710646177647497621536802 (-12030296253238784847/3125000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_16 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_16_0

private theorem support_adv320B1Span3p71_16 : ∀ j, ((model_adv320B1Span3p71_16.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_16_0_valid : leaf_adv320B1Span3p71_16_0.Valid model_adv320B1Span3p71_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_16_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_16 : tree_adv320B1Span3p71_16.Valid model_adv320B1Span3p71_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_16_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_16 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_16.orders model_adv320B1Span3p71_16.signs := by
    simpa only [model_adv320B1Span3p71_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_16.orders model_adv320B1Span3p71_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_16.orders model_adv320B1Span3p71_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_16.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_16.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_16.extra.bound := by
    simp only [model_adv320B1Span3p71_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_16.signs i (model_adv320B1Span3p71_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_16 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_16 valid_adv320B1Span3p71_16

private def model_adv320B1Span3p71_17 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 7224136124760926951724303414973930294407082874277155850714350148211254472192997312892215270291060895708 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_17_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2612141466965388242469314100828736105358758367007355458822978304786541473800978171943416690355868073863717013260919485800080228310400512745879871923647395365280889038351918964755070829779945093449675487052032680948736622644717152981384000304254976 (-2041034724780960586941/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_17 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p71_17_0

private theorem support_adv320B1Span3p71_17 : ∀ j, ((model_adv320B1Span3p71_17.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_17_0_valid : leaf_adv320B1Span3p71_17_0.Valid model_adv320B1Span3p71_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_17_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_17 : tree_adv320B1Span3p71_17.Valid model_adv320B1Span3p71_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_17_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_17 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_17.orders model_adv320B1Span3p71_17.signs := by
    simpa only [model_adv320B1Span3p71_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_17.orders model_adv320B1Span3p71_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_17.orders model_adv320B1Span3p71_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_17.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_17.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_17.extra.bound := by
    simp only [model_adv320B1Span3p71_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_17.signs i (model_adv320B1Span3p71_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_17 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_17 valid_adv320B1Span3p71_17

private def model_adv320B1Span3p71_18 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 212392315701654855790510519583532680654487054861711725561699203832076344603572 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_18_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2679666808170486826604025722918638786732417535005451114246175823446570139330340130830246841143602820738861189694894350722045552979076972782461364028970611972634672780161795806992825927586306119640547649217884634404089094041383415747889566639132672 (-253007030517241745397/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_18 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_18_0

private theorem support_adv320B1Span3p71_18 : ∀ j, ((model_adv320B1Span3p71_18.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_18_0_valid : leaf_adv320B1Span3p71_18_0.Valid model_adv320B1Span3p71_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_18_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_18 : tree_adv320B1Span3p71_18.Valid model_adv320B1Span3p71_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_18_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_18 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_18.orders model_adv320B1Span3p71_18.signs := by
    simpa only [model_adv320B1Span3p71_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_18.orders model_adv320B1Span3p71_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_18.orders model_adv320B1Span3p71_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_18.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_18.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_18.extra.bound := by
    simp only [model_adv320B1Span3p71_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_18.signs i (model_adv320B1Span3p71_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_18 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_18 valid_adv320B1Span3p71_18

private def model_adv320B1Span3p71_19 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 5321890350845293913131491565718735595913209423190118403085839942844673981366748807532681602271081358424 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_19_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3198511028034015460995747554273169713290283716720279064774390021654921250139584834080322530767587037841706734448495124896688830640288681237466483924832105044569992259276094035661336716979001410619686687958910161032711284359076542280543939983663139 (-401458973280473467581/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_19 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p71_19_0

private theorem support_adv320B1Span3p71_19 : ∀ j, ((model_adv320B1Span3p71_19.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_19_0_valid : leaf_adv320B1Span3p71_19_0.Valid model_adv320B1Span3p71_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_19_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_19 : tree_adv320B1Span3p71_19.Valid model_adv320B1Span3p71_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_19_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_19 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_19.orders model_adv320B1Span3p71_19.signs := by
    simpa only [model_adv320B1Span3p71_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_19.orders model_adv320B1Span3p71_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_19.orders model_adv320B1Span3p71_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_19.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_19.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_19.extra.bound := by
    simp only [model_adv320B1Span3p71_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_19.signs i (model_adv320B1Span3p71_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_19 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_19 valid_adv320B1Span3p71_19

private def model_adv320B1Span3p71_20 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2957412270130231941533752639554512735823796034311277945358264317126774592630667785088798958100048674429873138107575876143954294776906256665073091425940259227429896968288232929471525787105027983597178743601087129336293601958919088115534488603922475 (-1013201256225471463293/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_20 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_20_0

private theorem support_adv320B1Span3p71_20 : ∀ j, ((model_adv320B1Span3p71_20.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_20_0_valid : leaf_adv320B1Span3p71_20_0.Valid model_adv320B1Span3p71_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_20_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_20 : tree_adv320B1Span3p71_20.Valid model_adv320B1Span3p71_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_20_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_20 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_20.orders model_adv320B1Span3p71_20.signs := by
    simpa only [model_adv320B1Span3p71_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_20.orders model_adv320B1Span3p71_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_20.orders model_adv320B1Span3p71_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_20.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_20.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_20.extra.bound := by
    simp only [model_adv320B1Span3p71_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_20.signs i (model_adv320B1Span3p71_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_20 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_20 valid_adv320B1Span3p71_20

private def model_adv320B1Span3p71_21 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2709716215212259435029135458281547582237307375860039947199740803344047196531240604044376966070703744203183973402269890711222238586270033698642092619872915212390332806461596758410774279308132298107756043597707082451794754786228489614640085925097506 (-80475591522083134371/20000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_21 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_21_0

private theorem support_adv320B1Span3p71_21 : ∀ j, ((model_adv320B1Span3p71_21.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_21_0_valid : leaf_adv320B1Span3p71_21_0.Valid model_adv320B1Span3p71_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_21_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_21 : tree_adv320B1Span3p71_21.Valid model_adv320B1Span3p71_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_21_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_21 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_21.orders model_adv320B1Span3p71_21.signs := by
    simpa only [model_adv320B1Span3p71_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_21.orders model_adv320B1Span3p71_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_21.orders model_adv320B1Span3p71_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_21.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_21.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_21.extra.bound := by
    simp only [model_adv320B1Span3p71_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_21.signs i (model_adv320B1Span3p71_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_21 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_21 valid_adv320B1Span3p71_21

private def model_adv320B1Span3p71_22 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 70064661289333648456094963536099570090662340164472929473808010362264123328116 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3142098792430048128665827408571243521204483491056615236116921203716749723667487432415251906255925000066945312768830927449632448629191159753050449456012239434142399841682916330875435648214332259909382810258918497659604141434258457278087563157733410 (-1916133865735685634657/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_22 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_22_0

private theorem support_adv320B1Span3p71_22 : ∀ j, ((model_adv320B1Span3p71_22.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_22_0_valid : leaf_adv320B1Span3p71_22_0.Valid model_adv320B1Span3p71_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_22_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_22 : tree_adv320B1Span3p71_22.Valid model_adv320B1Span3p71_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_22_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_22 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_22.orders model_adv320B1Span3p71_22.signs := by
    simpa only [model_adv320B1Span3p71_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_22.orders model_adv320B1Span3p71_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_22.orders model_adv320B1Span3p71_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_22.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_22.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_22.extra.bound := by
    simp only [model_adv320B1Span3p71_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_22.signs i (model_adv320B1Span3p71_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_22 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_22 valid_adv320B1Span3p71_22

private def model_adv320B1Span3p71_23 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_23_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3110961926003225173718284776162271205466224885346664256883052510962664772302008367231869504278926737525943283267895387651705692165981633182809903614819090810658669054751344170318396196996308151951355299974168079048127075722066932827881956392828962 (-1856651339525400810051/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_23 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p71_23_0

private theorem support_adv320B1Span3p71_23 : ∀ j, ((model_adv320B1Span3p71_23.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_23_0_valid : leaf_adv320B1Span3p71_23_0.Valid model_adv320B1Span3p71_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_23_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_23 : tree_adv320B1Span3p71_23.Valid model_adv320B1Span3p71_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_23_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_23 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_23.orders model_adv320B1Span3p71_23.signs := by
    simpa only [model_adv320B1Span3p71_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_23.orders model_adv320B1Span3p71_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_23.orders model_adv320B1Span3p71_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_23.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_23.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_23.extra.bound := by
    simp only [model_adv320B1Span3p71_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_23.signs i (model_adv320B1Span3p71_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_23 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_23 valid_adv320B1Span3p71_23

private def model_adv320B1Span3p71_24 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2232333772055321222358108153646488818612070748551788 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_24_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 782483867827522406911937176039731706982083689980926833675357675101297194539440168525075945303186943193254055916223035970621265834270727911895156567851560535641705100762854559187800032916371374062345645448335543417074952498895826978 (-253676291476916983953/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_24 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_24_0

private theorem support_adv320B1Span3p71_24 : ∀ j, ((model_adv320B1Span3p71_24.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_24_0_valid : leaf_adv320B1Span3p71_24_0.Valid model_adv320B1Span3p71_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_24_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_24 : tree_adv320B1Span3p71_24.Valid model_adv320B1Span3p71_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_24_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_24 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_24.orders model_adv320B1Span3p71_24.signs := by
    simpa only [model_adv320B1Span3p71_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_24.orders model_adv320B1Span3p71_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_24.orders model_adv320B1Span3p71_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_24.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_24.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_24.extra.bound := by
    simp only [model_adv320B1Span3p71_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_24.signs i (model_adv320B1Span3p71_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_24 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_24 valid_adv320B1Span3p71_24

private def model_adv320B1Span3p71_25 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1533176459252577805060202860112379530904016566048376 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p71_25_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 138618909004180965386225159431292121666790994552137259352574743545332591935916114647035654559898922558615633801348812097669272403003277127869656219052835614257735522150572541426038092919811365597046448056217210982400 (-9934500764097384591/2500000000000000000:ℚ) true)

private def tree_adv320B1Span3p71_25 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p71_25_0

private theorem support_adv320B1Span3p71_25 : ∀ j, ((model_adv320B1Span3p71_25.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p71_25_0_valid : leaf_adv320B1Span3p71_25_0.Valid model_adv320B1Span3p71_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p71_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p71_25_0 (by decide +kernel)

private theorem valid_adv320B1Span3p71_25 : tree_adv320B1Span3p71_25.Valid model_adv320B1Span3p71_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p71_25_0_valid

theorem middlePrimal_replay_adv320B1Span3p71_25 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p71_25.orders model_adv320B1Span3p71_25.signs := by
    simpa only [model_adv320B1Span3p71_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p71_25.orders model_adv320B1Span3p71_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p71_25.orders model_adv320B1Span3p71_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p71_25.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p71_25.extra.eval (chartPoint p X)≤model_adv320B1Span3p71_25.extra.bound := by
    simp only [model_adv320B1Span3p71_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p71_25.signs i (model_adv320B1Span3p71_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p71_25 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p71_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p71_25 valid_adv320B1Span3p71_25
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 26) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 26 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 26 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p71_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_7 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_8 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_9 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_10 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_11 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_12 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_13 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_14 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_15 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_16 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_17 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_18 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_19 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_20 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_21 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_22 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_23 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_24 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p71_25 p ha hb X h

#print axioms solution
