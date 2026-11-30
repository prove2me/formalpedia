-- Prove2me | solution 1 for Hlawka320.advB1Span3p86
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:09:48.668518+00:00
-- url     : https://prove2.me/submissions/f8fb4390-030e-483e-8c5e-cfa687e3ead2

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
private def cap_adv320B1Span3p86_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_0_0_valid : cap_adv320B1Span3p86_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_0_1_valid : cap_adv320B1Span3p86_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_0_2_valid : cap_adv320B1Span3p86_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_0_3_valid : cap_adv320B1Span3p86_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_0_4_valid : cap_adv320B1Span3p86_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_0_5_valid : cap_adv320B1Span3p86_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p86_0 : ChartReplay 128 23 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 14359532415309347709695053295435178387540069925974516397298633986036893342538131682594038186478348948894422988456324064375556333463627663856754856365388409270105802622499747342950786154454963369131993160950970514442536931075950770110638566945945371266109927641446234920106687593613451530183844821307621594485225072280036118107952558442194281243326656692936681739667145774212589425002231911939999049473917726552452429195195872221730318121966232066315208164004722018373720653317641775672128156456497817798535953048859684811797022387209989720102040245021382908562352046885961573154138127282034394907 j.val
  caps := ![cap_adv320B1Span3p86_0_0,cap_adv320B1Span3p86_0_1,cap_adv320B1Span3p86_0_2,cap_adv320B1Span3p86_0_3,cap_adv320B1Span3p86_0_4,cap_adv320B1Span3p86_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p86_0_0 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3547498467837247927052427794089004063670306045359461586625896646101612382663652581798061733109266795021163503450110503210679344028202853350777435745066809797639309793611439850767933330957702851821074361144395808247836595235779399736091798537646210 (-2042946171065953659/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_0_1 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3506577123731977825530390086588719299389988092851092828621065420271987330136935253850316894468144020942748704339699081891592790428369399233550151947650676270525380099817478163038374023040280373977349621219679325653334881659578413506062566103064706 (-5048450613150674271/1250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_0_2 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3381695840552140629450990663772937337628165308895747480394752376144006778610341910938243324376401098795341532305578713984783250477336777018549547427768902743058155122417740508304076967972246090029832566297464083971981451448131248709856690484215938 (-194746315192631403699/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_0_3 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3457061855087706529294715776830539728052580604751137197178361724274060696670918566049978701380448601215780087485926852875111076500894547062561125474034534771640279827063593968829110244218344636130431086858519538170221860068763666004823788989632642 (-398173037961182928051/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_0_4 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3360217436749755955130966527706432742051220304015624077795895793911712345317545444529112736840254947255724950240358754337617865313437184189651111374654434856563299070806176362706345301882289291525396557648992387359688471119497643356793212345655426 (-1935094072138590092139/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p86_0 : ChartTree 23 6 :=
  .split 1 true
    (.split 1 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p86_0_0)
          (.leaf leaf_adv320B1Span3p86_0_1))
        (.leaf leaf_adv320B1Span3p86_0_2))
      (.leaf leaf_adv320B1Span3p86_0_3))
    (.leaf leaf_adv320B1Span3p86_0_4)

private theorem support_adv320B1Span3p86_0 : ∀ j, ((model_adv320B1Span3p86_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p86_0_0_valid : leaf_adv320B1Span3p86_0_0.Valid model_adv320B1Span3p86_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p86_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_0_1_valid : leaf_adv320B1Span3p86_0_1.Valid model_adv320B1Span3p86_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p86_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_0_2_valid : leaf_adv320B1Span3p86_0_2.Valid model_adv320B1Span3p86_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p86_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_0_3_valid : leaf_adv320B1Span3p86_0_3.Valid model_adv320B1Span3p86_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p86_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_0_4_valid : leaf_adv320B1Span3p86_0_4.Valid model_adv320B1Span3p86_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p86_0_4 (by decide +kernel)

private theorem valid_adv320B1Span3p86_0 : tree_adv320B1Span3p86_0.Valid model_adv320B1Span3p86_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p86_0_0_valid,leaf_adv320B1Span3p86_0_1_valid⟩,leaf_adv320B1Span3p86_0_2_valid⟩,leaf_adv320B1Span3p86_0_3_valid⟩,leaf_adv320B1Span3p86_0_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p86_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p86_0.orders model_adv320B1Span3p86_0.signs := by
    simpa only [model_adv320B1Span3p86_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p86_0.orders model_adv320B1Span3p86_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p86_0.orders model_adv320B1Span3p86_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p86_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p86_0_0_valid
    · exact cap_adv320B1Span3p86_0_1_valid
    · exact cap_adv320B1Span3p86_0_2_valid
    · exact cap_adv320B1Span3p86_0_3_valid
    · exact cap_adv320B1Span3p86_0_4_valid
    · exact cap_adv320B1Span3p86_0_5_valid
  have hExtra : model_adv320B1Span3p86_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p86_0.extra.bound := by
    simp only [model_adv320B1Span3p86_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p86_0.signs i (model_adv320B1Span3p86_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p86_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p86_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p86_0 valid_adv320B1Span3p86_0
private def cap_adv320B1Span3p86_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_2_valid : cap_adv320B1Span3p86_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_4_valid : cap_adv320B1Span3p86_1_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_7_valid : cap_adv320B1Span3p86_1_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_9_valid : cap_adv320B1Span3p86_1_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_1_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_10_valid : cap_adv320B1Span3p86_1_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_11_valid : cap_adv320B1Span3p86_1_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p86_1_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p86_1_12_valid : cap_adv320B1Span3p86_1_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p86_1_12) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p86_1 : ChartReplay 128 35 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 314417297055081118655442191401997784067976914916098888547966575652550954180957648210569914997996397394876284462009908574785027156375108966216208258014329232772409027005108942527017084389752398444441329995129882399764392192922130561988493436943129851134943538895853588107697146648138277651354189177560801821144598692674049929565724112125526828263546227150724219591375489010705006114536257255950187205567967896607857748567588022367284523712761382599064212821551328243835185197827946909631998047076393402316069320680153192536863694600330889042778572672495524556924277223605486770296933267945277316595860245864217949516834987743046017392979521117413341201276287610070488660733725070939209107836358635791642825783783773558655009646781348965525213877912082066169623987339184292582339614840476821730715367483901144058256120258441198763256057434916508840805996760855035699965677711564971605307794812900720351288548 j.val
  caps := ![cap_adv320B1Span3p86_0_0,cap_adv320B1Span3p86_0_1,cap_adv320B1Span3p86_1_2,cap_adv320B1Span3p86_0_2,cap_adv320B1Span3p86_1_4,cap_adv320B1Span3p86_0_4,cap_adv320B1Span3p86_0_3,cap_adv320B1Span3p86_1_7,cap_adv320B1Span3p86_0_5,cap_adv320B1Span3p86_1_9,cap_adv320B1Span3p86_1_10,cap_adv320B1Span3p86_1_11,cap_adv320B1Span3p86_1_12]
  extra := asRow 0 0

private def leaf_adv320B1Span3p86_1_0 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3546772696141318980157788998747457278659829798002337137825253721710556790400860140869831189815656849712147214298565171155114160540479540959039537183882759398243363326763319632595851479908608435830327241337506024874606946289410512004056547164102784 (-255316025907832197/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_1 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3513903500402378923752294764120600885107638212369089917944712978016213936129266484818173943170903913646988783968367388364379855557743398111884818438180085618819574041363966153061628446410747475935896238306878814150371141873528259703527033799348352 (-40471987582682067/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_2 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3298555103516356489189274876724770981438151670748683704963504549349945217051910575941285472595473893727999422705618426520411568925859773150466858001532295573841457456074231547011250727538240329239574523987227769258673494911432601598552018264875136 (-237447967526741251227/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_3 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3393355020069619314170400730702914663902750698022905022983425039363507921330843686301951233992847469337206410254781285989422911858771062210850108897563946529250973572493751715467083164864241143015147068361519619260272460903479386922072512476807296 (-1954177519948048641/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_4 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3530411915275375429576835540567448333960857623052785189841316174667017103418878682087801983164010502367454530495334855789617572986555307081538581716282847119043635146341669689057488173408172376480722656978773606415006628392463406437601192318402688 (-406621257973257243/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_5 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3483318568451465227140744163048900567943892500528993911256755305692764868796904719444219581329772526543317358089499728899386212014900069466903204558179450860429849850639346299805234928572101087466958571022200180179812259190119042884178352454955138 (-200598600245838700281/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_6 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3431297090116892912565599352320444676657666944051087576900252033505340662234791162527446341378699830574232659949862568833779335454713656598757746306406273487674994463723484061634121007526653375719057806218511925768521853066815837170766907814436992 (-49400692044312019521/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_7 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 3356791171302373361678604284486491293051845696314414964081698819572735814869785169522503800585297960372310054543956764448514826177646952522779971744536269760345332307103068746502388435545177696953078458514033040612825587662403394934745722989179010 (-386624194123642519923/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p86_1_8 : ReplayLeaf 35 13 := (decodeReplayLeaf 16 2927462440507117935771962257085290123868456911108515638943314503690382899270594897431489093593977698775728082421658137997936585589584823170034522968989509870512179345176746466870377150698726373069475543689559312483323411841344365617329950787969152 (-253870936814158386447/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p86_1 : ChartTree 35 13 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 1 false
              (.leaf leaf_adv320B1Span3p86_1_0)
              (.leaf leaf_adv320B1Span3p86_1_1))
            (.leaf leaf_adv320B1Span3p86_1_2))
          (.leaf leaf_adv320B1Span3p86_1_3))
        (.leaf leaf_adv320B1Span3p86_1_4))
      (.leaf leaf_adv320B1Span3p86_1_5))
    (.split 1 false
      (.leaf leaf_adv320B1Span3p86_1_6)
      (.split 2 false
        (.leaf leaf_adv320B1Span3p86_1_7)
        (.leaf leaf_adv320B1Span3p86_1_8)))

private theorem support_adv320B1Span3p86_1 : ∀ j, ((model_adv320B1Span3p86_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p86_1_0_valid : leaf_adv320B1Span3p86_1_0.Valid model_adv320B1Span3p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv320B1Span3p86_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_1_valid : leaf_adv320B1Span3p86_1_1.Valid model_adv320B1Span3p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p86_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_2_valid : leaf_adv320B1Span3p86_1_2.Valid model_adv320B1Span3p86_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p86_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_3_valid : leaf_adv320B1Span3p86_1_3.Valid model_adv320B1Span3p86_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p86_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_4_valid : leaf_adv320B1Span3p86_1_4.Valid model_adv320B1Span3p86_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p86_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_5_valid : leaf_adv320B1Span3p86_1_5.Valid model_adv320B1Span3p86_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p86_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_6_valid : leaf_adv320B1Span3p86_1_6.Valid model_adv320B1Span3p86_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p86_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_7_valid : leaf_adv320B1Span3p86_1_7.Valid model_adv320B1Span3p86_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p86_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p86_1_8_valid : leaf_adv320B1Span3p86_1_8.Valid model_adv320B1Span3p86_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p86_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true) leaf_adv320B1Span3p86_1_8 (by decide +kernel)

private theorem valid_adv320B1Span3p86_1 : tree_adv320B1Span3p86_1.Valid model_adv320B1Span3p86_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p86_1_0_valid,leaf_adv320B1Span3p86_1_1_valid⟩,leaf_adv320B1Span3p86_1_2_valid⟩,leaf_adv320B1Span3p86_1_3_valid⟩,leaf_adv320B1Span3p86_1_4_valid⟩,leaf_adv320B1Span3p86_1_5_valid⟩,⟨leaf_adv320B1Span3p86_1_6_valid,⟨leaf_adv320B1Span3p86_1_7_valid,leaf_adv320B1Span3p86_1_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p86_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p86_1.orders model_adv320B1Span3p86_1.signs := by
    simpa only [model_adv320B1Span3p86_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p86_1.orders model_adv320B1Span3p86_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p86_1.orders model_adv320B1Span3p86_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p86_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p86_0_0_valid
    · exact cap_adv320B1Span3p86_0_1_valid
    · exact cap_adv320B1Span3p86_1_2_valid
    · exact cap_adv320B1Span3p86_0_2_valid
    · exact cap_adv320B1Span3p86_1_4_valid
    · exact cap_adv320B1Span3p86_0_4_valid
    · exact cap_adv320B1Span3p86_0_3_valid
    · exact cap_adv320B1Span3p86_1_7_valid
    · exact cap_adv320B1Span3p86_0_5_valid
    · exact cap_adv320B1Span3p86_1_9_valid
    · exact cap_adv320B1Span3p86_1_10_valid
    · exact cap_adv320B1Span3p86_1_11_valid
    · exact cap_adv320B1Span3p86_1_12_valid
  have hExtra : model_adv320B1Span3p86_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p86_1.extra.bound := by
    simp only [model_adv320B1Span3p86_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p86_1.signs i (model_adv320B1Span3p86_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p86_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p86_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p86_1 valid_adv320B1Span3p86_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p86_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p86_1 p ha hb X h

#print axioms solution
