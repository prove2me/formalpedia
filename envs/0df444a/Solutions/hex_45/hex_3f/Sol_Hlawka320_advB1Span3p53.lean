-- Prove2me | solution 1 for Hlawka320.advB1Span3p53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:50:57.01483+00:00
-- url     : https://prove2.me/submissions/b31aba47-5f12-4fcd-89fc-44e72d8049de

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
private def cap_adv320B1Span3p53_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_0_0_valid : cap_adv320B1Span3p53_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p53_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_0_1_valid : cap_adv320B1Span3p53_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p53_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_0_2_valid : cap_adv320B1Span3p53_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p53_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_0_3_valid : cap_adv320B1Span3p53_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p53_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_0_4_valid : cap_adv320B1Span3p53_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p53_0 : ChartReplay 128 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 346389882725600388970361444349754535951843459772154808447080175714985034132175204892075490688908110303403071559904599135615723611317184651836788549679072600413415904955794531063932760552253693998039985477246918238915926711919294522695067811825733371457700765379563642107177090048567446788976378748519376788031692861327181906634025810500484223801283809698620053510558647196834608819788045077292489471333030848057626722694236127895920348452826939212903216507881927425709894511541008048753570052 j.val
  caps := ![cap_adv320B1Span3p53_0_0,cap_adv320B1Span3p53_0_1,cap_adv320B1Span3p53_0_2,cap_adv320B1Span3p53_0_3,cap_adv320B1Span3p53_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p53_0_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2343958250265570012801981530046377166749728539344502870486887725962720201684080346937771774770556762837967663658057828409485069980448306507002505494741183881026498498863072443888522110525962104188933334727152716297259680092104045425369731751493762 (-402109500057647408073/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_0_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1109429034696503822578049778696238295944983096517449023133892762856716893735361449965806068733525836582682388517541876107418970663470082498241270363007495671261961436958066850361092136581943342680506871962411135409210955514284970260528651684802690 (-250561134423794572587/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_0_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3394520229544833815405226410137543047469306934442410162479782610565040778905736952118427594269840978586710758910392855785353672043837002011862174674962772161006628077553928666884138556228086822988444897931515060598448197965601835413725817523232898 (-244356063474558693/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_0_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3535232967851141973634938918298325978625845586247745062793969933675565140470547638331781828114466436150079322717454855502106248158615293556502279710252047336964630831686545732334737300225451027499148891078788330326932021473623171530630232174923906 (-40717653710278641/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_0_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2760455793819042184500369339423917994409866425729787620664571231359696652062557571444397464603785211619879614302159726634216359256347598900382125778485030982742107689818003673643751742548035608458988660700859995948360065983120156111927084089602308 (-6216246848544460401/1562500000000000000:ℚ) true)

private def tree_adv320B1Span3p53_0 : ChartTree 19 5 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B1Span3p53_0_0)
          (.leaf leaf_adv320B1Span3p53_0_1))
        (.leaf leaf_adv320B1Span3p53_0_2))
      (.leaf leaf_adv320B1Span3p53_0_3))
    (.leaf leaf_adv320B1Span3p53_0_4)

private theorem support_adv320B1Span3p53_0 : ∀ j, ((model_adv320B1Span3p53_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p53_0_0_valid : leaf_adv320B1Span3p53_0_0.Valid model_adv320B1Span3p53_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span3p53_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_0_1_valid : leaf_adv320B1Span3p53_0_1.Valid model_adv320B1Span3p53_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p53_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_0_2_valid : leaf_adv320B1Span3p53_0_2.Valid model_adv320B1Span3p53_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p53_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_0_3_valid : leaf_adv320B1Span3p53_0_3.Valid model_adv320B1Span3p53_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p53_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_0_4_valid : leaf_adv320B1Span3p53_0_4.Valid model_adv320B1Span3p53_0 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p53_0_4 (by decide +kernel)

private theorem valid_adv320B1Span3p53_0 : tree_adv320B1Span3p53_0.Valid model_adv320B1Span3p53_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p53_0_0_valid,leaf_adv320B1Span3p53_0_1_valid⟩,leaf_adv320B1Span3p53_0_2_valid⟩,leaf_adv320B1Span3p53_0_3_valid⟩,leaf_adv320B1Span3p53_0_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p53_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p53_0.orders model_adv320B1Span3p53_0.signs := by
    simpa only [model_adv320B1Span3p53_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p53_0.orders model_adv320B1Span3p53_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p53_0.orders model_adv320B1Span3p53_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p53_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p53_0_0_valid
    · exact cap_adv320B1Span3p53_0_1_valid
    · exact cap_adv320B1Span3p53_0_2_valid
    · exact cap_adv320B1Span3p53_0_3_valid
    · exact cap_adv320B1Span3p53_0_4_valid
  have hExtra : model_adv320B1Span3p53_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p53_0.extra.bound := by
    simp only [model_adv320B1Span3p53_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p53_0.signs i (model_adv320B1Span3p53_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p53_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p53_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p53_0 valid_adv320B1Span3p53_0
private def cap_adv320B1Span3p53_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_1_1_valid : cap_adv320B1Span3p53_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p53_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_1_3_valid : cap_adv320B1Span3p53_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p53_1 : ChartReplay 128 21 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2206986239591256594806910140771246682613760906500599125000984916906009039390356883697036193703229687679908313628569445204546708685384115484889245202557103164094239608493133691967746583462539810410794602810937328870300553278219898790394980748933263354248543800451980959461992734850162600859713651883844433539662179457591532974878232224133927341979094899773649471069011131911245956184955408869586245372478262521351181220614542545313755179740096801932769611681487671163187849516404849810310888317772618558990613633214524158785967612186814903218793 j.val
  caps := ![cap_adv320B1Span3p53_0_0,cap_adv320B1Span3p53_1_1,cap_adv320B1Span3p53_0_1,cap_adv320B1Span3p53_1_3,cap_adv320B1Span3p53_0_3,cap_adv320B1Span3p53_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p53_1_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3420334405544472587172274517768468180457092796598353034500917536047950787412418205660019745891055950168498525779835061861949360104610823060165827829458655297633573981615541144498093148237588127116276241038988344637747210208202069310223467288486018 (-2041287356316124503/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_1_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3020533934787969950418102915477420207077140149080785963594501135725191292608931705897555747609302082804794316051989893555181417834159972804504392840225725964713061352261094700278136242548529880267671899118269451320881127740489557329301336839094402 (-400729287454153647/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_1_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3540584179668184543576471313815211099129025649481854213519976660001442870016812421535026542215230141314933231989463473764250799809695882159288074890214293340692356639272666834036511999375065283557825077446833453869287067303070154689172120121770114 (-407792876623821957/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_1_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 2505945184432255465994996101891012986033686193936721652767797937694172371403524234204214421442078683288396078844590410888998927121234257850784760690667682944374454691279932130287074577533587959031820341445639090421413222155497807742133374777155714 (-986129005479178102899/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p53_1 : ChartTree 21 6 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p53_1_0)
        (.leaf leaf_adv320B1Span3p53_1_1))
      (.leaf leaf_adv320B1Span3p53_1_2))
    (.leaf leaf_adv320B1Span3p53_1_3)

private theorem support_adv320B1Span3p53_1 : ∀ j, ((model_adv320B1Span3p53_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p53_1_0_valid : leaf_adv320B1Span3p53_1_0.Valid model_adv320B1Span3p53_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p53_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_1_1_valid : leaf_adv320B1Span3p53_1_1.Valid model_adv320B1Span3p53_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p53_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_1_2_valid : leaf_adv320B1Span3p53_1_2.Valid model_adv320B1Span3p53_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p53_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_1_3_valid : leaf_adv320B1Span3p53_1_3.Valid model_adv320B1Span3p53_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p53_1_3 (by decide +kernel)

private theorem valid_adv320B1Span3p53_1 : tree_adv320B1Span3p53_1.Valid model_adv320B1Span3p53_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p53_1_0_valid,leaf_adv320B1Span3p53_1_1_valid⟩,leaf_adv320B1Span3p53_1_2_valid⟩,leaf_adv320B1Span3p53_1_3_valid⟩

theorem middlePrimal_replay_adv320B1Span3p53_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p53_1.orders model_adv320B1Span3p53_1.signs := by
    simpa only [model_adv320B1Span3p53_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p53_1.orders model_adv320B1Span3p53_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p53_1.orders model_adv320B1Span3p53_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p53_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p53_0_0_valid
    · exact cap_adv320B1Span3p53_1_1_valid
    · exact cap_adv320B1Span3p53_0_1_valid
    · exact cap_adv320B1Span3p53_1_3_valid
    · exact cap_adv320B1Span3p53_0_3_valid
    · exact cap_adv320B1Span3p53_0_4_valid
  have hExtra : model_adv320B1Span3p53_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p53_1.extra.bound := by
    simp only [model_adv320B1Span3p53_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p53_1.signs i (model_adv320B1Span3p53_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p53_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p53_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p53_1 valid_adv320B1Span3p53_1
private def cap_adv320B1Span3p53_2_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_2_5_valid : cap_adv320B1Span3p53_2_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_2_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p53_2 : ChartReplay 128 43 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 300419985361884460122941098065093791339760281434837391916013408206190137543995185690470324175983591508508683654674429137767526645918620307377332701735907883793392520730574144784652068432867872076466628211645231970854159113940762498415228681016951789621550062679856798192217286349960336420957464922499851203529627636826668130079396503238872805706907750618583027973972055960324362316341011753741672283318155086588555586597917508570706787711134778100549358410245055781666005217087623234055895049748340766259446827951685549815949261156627611625753512779875851446333291278025817477408558705104619162397822407180564716485575482773611883568772674713380934992657144837176232911484945032789280345005800551540436333144309898272517488214663094791528050046478224067498254789930150793784194805074815183037205982395144165342988045884877487961366401064263986584200622738309495651910919321682084559896618153318463374664221172443217799350560302540982491904561549015983279296618185868679378260344116585412808513009455312999134713069953608410571130443651023495457153394774168296417101281768242032319530753106189482210511538476698069 j.val
  caps := ![cap_adv320B1Span3p53_0_0,cap_adv320B1Span3p53_0_1,cap_adv320B1Span3p53_1_3,cap_adv320B1Span3p53_0_2,cap_adv320B1Span3p53_0_4,cap_adv320B1Span3p53_2_5,cap_adv320B1Span3p53_1_1]
  extra := asRow 0 0

private def leaf_adv320B1Span3p53_2_0 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 505051797384737490522804509065015491921260118204734220392631250238524555350050413998060266177636451908272448567809580008055191633970594859470231320510757413222814003224025103492391332756121234615258880971383471324479229186746006590389534118068354 (-2022490157965881037923/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_1 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1083590009924329673930367646525930533198598519821447067529704810284684456377485421704585634280100674325282733955853468385918544968400789146609828495119294335253221862223648917617682141404271309375604525079181854875777733022971116584275236594581634 (-2037065968757484215913/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_2 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2054160951297815350895755638310742983171163666714774171293506965912381401829573662077500453732939150342853568604878880407883262568341904624268908426614631940475911130395817484100918054413077096333874208397236726153016026356783569491940076667338882 (-2010522668077975178271/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_3 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2906448245115759992630108553385725351041285249419009248848901037707095671423916234636586836564465732840817859321846030296686600731677491226876108610584179640797114687580029856171568395543764478275191462149688116674222991407015841266947105673302146 (-63018107398770498153/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_4 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2603026239141778650288746788724756654794085289105674544660194328011646134254450705196197776598629239989843242031784269103931913067142532920663313004954204581665766538214377643613398686565035183654847576960970853037808568458649341246038520991764610 (-126269547436004508249/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_5 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2662024804796968266010526318733317025345314000437906597370507780151697921817981795822442374959288143067181459883697607281541618609355699323368500208191152665096327295188860306910485649162724940436085143469083299987836610769476860551728311948980354 (-1005298874548637251869/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_6 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2750281159155477546345335763665910918980777153770911735222557460096920287102947063108143289809360469550115541848960026845751789157309327857159069933445288925830479255527432862653303760906088632913728725625552237398607708130944553569882870016057474 (-62368641780364416651/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_7 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1478646943772848374041180899644689312352406292996015097766651990701500962426477760818754111512105058605307318731207206842096326074233829531864820648266084359479055824820098436252107776926869118638896216723052703548203680675159795298896492881772674 (-255012580887655956423/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_8 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 3221058163477789209703847734415657103212994170758300427636363836219388612364161580140430040501216909893339220855897868066012859796439190563745448321604894688595345517803875453735281950806229941147640458340035334925014246201565361903910199079145600 (-1854954532946991640221/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_2_9 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2956423841178281859490407026067270627033997711768868052260428468382217967689685963924754878648085508422869294530453309235181921974286125383093987857604665024276118608959989007621310524354986853219142870852854155960589732992683925441137243020308610 (-42563899676782070013/12500000000000000000:ℚ) true)

private def tree_adv320B1Span3p53_2 : ChartTree 43 7 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B1Span3p53_2_0)
          (.leaf leaf_adv320B1Span3p53_2_1))
        (.leaf leaf_adv320B1Span3p53_2_2))
      (.leaf leaf_adv320B1Span3p53_2_3))
    (.split 1 true
      (.leaf leaf_adv320B1Span3p53_2_4)
      (.split 2 false
        (.leaf leaf_adv320B1Span3p53_2_5)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p53_2_6)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B1Span3p53_2_7)
              (.leaf leaf_adv320B1Span3p53_2_8))
            (.leaf leaf_adv320B1Span3p53_2_9)))))

private theorem support_adv320B1Span3p53_2 : ∀ j, ((model_adv320B1Span3p53_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p53_2_0_valid : leaf_adv320B1Span3p53_2_0.Valid model_adv320B1Span3p53_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span3p53_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_1_valid : leaf_adv320B1Span3p53_2_1.Valid model_adv320B1Span3p53_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p53_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_2_valid : leaf_adv320B1Span3p53_2_2.Valid model_adv320B1Span3p53_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p53_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_3_valid : leaf_adv320B1Span3p53_2_3.Valid model_adv320B1Span3p53_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p53_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_4_valid : leaf_adv320B1Span3p53_2_4.Valid model_adv320B1Span3p53_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p53_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_5_valid : leaf_adv320B1Span3p53_2_5.Valid model_adv320B1Span3p53_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p53_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_6_valid : leaf_adv320B1Span3p53_2_6.Valid model_adv320B1Span3p53_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p53_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_7_valid : leaf_adv320B1Span3p53_2_7.Valid model_adv320B1Span3p53_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p53_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_8_valid : leaf_adv320B1Span3p53_2_8.Valid model_adv320B1Span3p53_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p53_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_2_9_valid : leaf_adv320B1Span3p53_2_9.Valid model_adv320B1Span3p53_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv320B1Span3p53_2_9 (by decide +kernel)

private theorem valid_adv320B1Span3p53_2 : tree_adv320B1Span3p53_2.Valid model_adv320B1Span3p53_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p53_2_0_valid,leaf_adv320B1Span3p53_2_1_valid⟩,leaf_adv320B1Span3p53_2_2_valid⟩,leaf_adv320B1Span3p53_2_3_valid⟩,⟨leaf_adv320B1Span3p53_2_4_valid,⟨leaf_adv320B1Span3p53_2_5_valid,⟨leaf_adv320B1Span3p53_2_6_valid,⟨⟨leaf_adv320B1Span3p53_2_7_valid,leaf_adv320B1Span3p53_2_8_valid⟩,leaf_adv320B1Span3p53_2_9_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p53_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p53_2.orders model_adv320B1Span3p53_2.signs := by
    simpa only [model_adv320B1Span3p53_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p53_2.orders model_adv320B1Span3p53_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p53_2.orders model_adv320B1Span3p53_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p53_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p53_0_0_valid
    · exact cap_adv320B1Span3p53_0_1_valid
    · exact cap_adv320B1Span3p53_1_3_valid
    · exact cap_adv320B1Span3p53_0_2_valid
    · exact cap_adv320B1Span3p53_0_4_valid
    · exact cap_adv320B1Span3p53_2_5_valid
    · exact cap_adv320B1Span3p53_1_1_valid
  have hExtra : model_adv320B1Span3p53_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p53_2.extra.bound := by
    simp only [model_adv320B1Span3p53_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p53_2.signs i (model_adv320B1Span3p53_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p53_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p53_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p53_2 valid_adv320B1Span3p53_2
private def model_adv320B1Span3p53_3 : ChartReplay 128 65 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 110451641690815762281000270875850658933873917074934972622655607657395056437568619554448233121148829408222776344931285896076336291847963134449271938917863549453697749030711911958622007623135258687332800963277364966865833302232328701400939829266918429796713845034274437101133656383000671654605109165229347246364937223216448486067755002637511476205361450063214380290082893947578360599805215270538795939110228100386400443265227260021635241878741362326864858833831682075527968736020183459263409791679866585505063045823308917920192654746461649778331584323764558267154076502015188314503770632377778995815807347156460571579250906853944788515281390742292829507847184216634752070968916454961862955854571389348157370755365643092673683233567506194227124039331205689380997439682388112860530473959606536584435188030821694493759975544005511159582449117441127676704182265759951588569179055777412370959549727187266206960948658682612230309815330425138751212598249151454803408048575588594498316471941217352154034680604762237795089183585749090982340393907635913278496583052513683167529303631293872448512667958736126388518674068200165784532772852703617913636308261764065965822560407523295966621519505194512047307498810344056079948108831832982618612112602376491677546989751230333535168461330627840550689881881157808025881979142662782892695787821682740366929530706603588195360593170789773352772745953364460027597747917069357063979891981921283506431141598107616665162412950898314947719188058425275286520567143191687635956960531437162410696883619372070508418200625293673165459573824272914568534133095217975987203233327891195016880025578626227800143653460805028822507439198930462074829506318780556040040013033 j.val
  caps := ![cap_adv320B1Span3p53_0_0,cap_adv320B1Span3p53_0_1,cap_adv320B1Span3p53_0_2,cap_adv320B1Span3p53_2_5,cap_adv320B1Span3p53_1_1,cap_adv320B1Span3p53_0_4,cap_adv320B1Span3p53_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p53_3_0 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 395139008447871733076161449427342246438145900245476088380278384048099091733859324193144345605573629323834495015264925097805204296616667536484107457147186422153967124614176559695379039827684402785701883687390170418795020518429665149715198731583744 (-2024970559440233817021/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_1 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1004991545157768503826628566551053277594878700315843036212203346869226749322396118200974781801261106567566504657544691759850240232995339132260195240634142584576630566436444514867849188950460979890636378224869381969345041591025992807859929630523522 (-507671184742674843729/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_2 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1194941683444402830788451622505368454352580879182359690693719262040404961954866877875148781123128140847217721006889369790104798488831956466437473874577674573848488533781845203926533834071595049502475692474358346139262593337061108326559055326527745 (-2027665012968262519587/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_3 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 753711979467682333252802605666261165218410448652545755831141437760424310193647439857564926987394680721214792476098160554883696041537669197400321503499085778721194940679334433010489393251789360266825996226644597176381893260273207512143841463541890 (-507939958551673141119/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_4 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 620640186622032556095591473643547981143733963567048305664656216316381450509877393868220107925858335120669654304955000201666053161772390752971561294594352477827789749311506073659772080331972792438357389394649000652477107831611698341373069402366209 (-1020777392199887853651/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_5 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3019975202062971170436416319104357871722064490280083438773610289725685648813404510718163287323536144061872315823886032277928493473930950664999933724970192201072080292018052614803132897985185965457964016054555670375347579967210061280920895829090434 (-40562917634712771/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_6 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3011942198191204492670254518427778112062720677673008970441698523478889301485305782513223002726145239123304303091647250384944321772189584682775206994487087952548933302637846886592115035042349547935711473278104416635543094657194266413250977686184066 (-994090922261437593/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_7 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2110736214645280886234272576364105562897477378479240322185417597645786939131502537668812861362558173395963586487503426583816244857655904180101188598547597006654326371762090956297782468628571465810347359319781176603954387875756930835426268037726338 (-253611589228766048727/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_8 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3546333310455895845003178442977339840910144143992537177738641355050643894508601342316222409334752121923303715199722974307206225298336947381065858089791071728262519590844521256946910144444534816197765274973534574671930227889177973166141972287828098 (-408455033908030977/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_9 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1777950539191927342290649606099493729327633801766890687181995478477780822148844167573926127448147990566337883427070887738479103011917884048111733302067104630212261168187484723718489237206650699306018542348346424539979564106117387479195804522549378 (-251378454087325251711/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_10 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2014267731667915108537140957786574721132004217511114978379664585938469055573219354181668245623358944735392923395118787119927786055634787719344231988063524504404409010414849124083973518396013268676684233737044281755450016306984597754872182413164803 (-200847420855690165609/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_11 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1593231744744132681727883532610644449905551583719529552238767628492360560191693147767263932048357064668541986501789117776969961679881953859552101906293054295198688130533604476563661610810894803897632364568439304788569367504624171076693183831441667 (-2005013657154006517191/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_12 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 1015342309171314037687223863585657740006015221242378973272102236223263517169574553743941693735522646167084892725755874295437274601795811781997411842890676174793505655960079246507779188719718477808673791645670140591352624441141046503939501348131075 (-204067550004593326989/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_13 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 3054604284767426974038517339631024277112210300361708563343776733490675409989790683505245447234273989451317759809642497883514764026198094585454452708105108328802364682803554380603568958503738604061885298281823462279332091012354688251098499157336194 (-35181930211009407483/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_3_14 : ReplayLeaf 65 7 := (decodeReplayLeaf 16 2705054908466636955229936112635459735557463499271591396934359554504923773187853836865697138823957373562162909958537879668296183728479080849256969016978852135717347965565993886015049535894524224264683779818693754071092169472252195110754327857889409 (-188770970927819874333/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p53_3 : ChartTree 65 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p53_3_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span3p53_3_1)
              (.leaf leaf_adv320B1Span3p53_3_2))
            (.split 2 true
              (.leaf leaf_adv320B1Span3p53_3_3)
              (.leaf leaf_adv320B1Span3p53_3_4))))
        (.split 2 false
          (.leaf leaf_adv320B1Span3p53_3_5)
          (.split 2 true
            (.leaf leaf_adv320B1Span3p53_3_6)
            (.leaf leaf_adv320B1Span3p53_3_7))))
      (.leaf leaf_adv320B1Span3p53_3_8))
    (.split 0 false
      (.leaf leaf_adv320B1Span3p53_3_9)
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv320B1Span3p53_3_10)
          (.split 2 true
            (.leaf leaf_adv320B1Span3p53_3_11)
            (.split 1 true
              (.leaf leaf_adv320B1Span3p53_3_12)
              (.leaf leaf_adv320B1Span3p53_3_13))))
        (.leaf leaf_adv320B1Span3p53_3_14)))

private theorem support_adv320B1Span3p53_3 : ∀ j, ((model_adv320B1Span3p53_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p53_3_0_valid : leaf_adv320B1Span3p53_3_0.Valid model_adv320B1Span3p53_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p53_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_1_valid : leaf_adv320B1Span3p53_3_1.Valid model_adv320B1Span3p53_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p53_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_2_valid : leaf_adv320B1Span3p53_3_2.Valid model_adv320B1Span3p53_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p53_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_3_valid : leaf_adv320B1Span3p53_3_3.Valid model_adv320B1Span3p53_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p53_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_4_valid : leaf_adv320B1Span3p53_3_4.Valid model_adv320B1Span3p53_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p53_3_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_5_valid : leaf_adv320B1Span3p53_3_5.Valid model_adv320B1Span3p53_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p53_3_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_6_valid : leaf_adv320B1Span3p53_3_6.Valid model_adv320B1Span3p53_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p53_3_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_7_valid : leaf_adv320B1Span3p53_3_7.Valid model_adv320B1Span3p53_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p53_3_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_8_valid : leaf_adv320B1Span3p53_3_8.Valid model_adv320B1Span3p53_3 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p53_3_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_9_valid : leaf_adv320B1Span3p53_3_9.Valid model_adv320B1Span3p53_3 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p53_3_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_10_valid : leaf_adv320B1Span3p53_3_10.Valid model_adv320B1Span3p53_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span3p53_3_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_11_valid : leaf_adv320B1Span3p53_3_11.Valid model_adv320B1Span3p53_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p53_3_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_12_valid : leaf_adv320B1Span3p53_3_12.Valid model_adv320B1Span3p53_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p53_3_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_13_valid : leaf_adv320B1Span3p53_3_13.Valid model_adv320B1Span3p53_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p53_3_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_3_14_valid : leaf_adv320B1Span3p53_3_14.Valid model_adv320B1Span3p53_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p53_3_14 (by decide +kernel)

private theorem valid_adv320B1Span3p53_3 : tree_adv320B1Span3p53_3.Valid model_adv320B1Span3p53_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p53_3_0_valid,⟨⟨leaf_adv320B1Span3p53_3_1_valid,leaf_adv320B1Span3p53_3_2_valid⟩,⟨leaf_adv320B1Span3p53_3_3_valid,leaf_adv320B1Span3p53_3_4_valid⟩⟩⟩,⟨leaf_adv320B1Span3p53_3_5_valid,⟨leaf_adv320B1Span3p53_3_6_valid,leaf_adv320B1Span3p53_3_7_valid⟩⟩⟩,leaf_adv320B1Span3p53_3_8_valid⟩,⟨leaf_adv320B1Span3p53_3_9_valid,⟨⟨leaf_adv320B1Span3p53_3_10_valid,⟨leaf_adv320B1Span3p53_3_11_valid,⟨leaf_adv320B1Span3p53_3_12_valid,leaf_adv320B1Span3p53_3_13_valid⟩⟩⟩,leaf_adv320B1Span3p53_3_14_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p53_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p53_3.orders model_adv320B1Span3p53_3.signs := by
    simpa only [model_adv320B1Span3p53_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p53_3.orders model_adv320B1Span3p53_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p53_3.orders model_adv320B1Span3p53_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p53_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p53_0_0_valid
    · exact cap_adv320B1Span3p53_0_1_valid
    · exact cap_adv320B1Span3p53_0_2_valid
    · exact cap_adv320B1Span3p53_2_5_valid
    · exact cap_adv320B1Span3p53_1_1_valid
    · exact cap_adv320B1Span3p53_0_4_valid
    · exact cap_adv320B1Span3p53_0_3_valid
  have hExtra : model_adv320B1Span3p53_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p53_3.extra.bound := by
    simp only [model_adv320B1Span3p53_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p53_3.signs i (model_adv320B1Span3p53_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p53_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p53_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p53_3 valid_adv320B1Span3p53_3
private def cap_adv320B1Span3p53_4_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p53_4_4_valid : cap_adv320B1Span3p53_4_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p53_4_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p53_4 : ChartReplay 128 13 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1202370341479776750201865874849399620389459363199560092185438087838974232896308202011187752538571038211141998974060641234457128247842338394663539585589349037913169106849086190242241722046961280771926346101211139617078384634442695292839119511634605821496412910354256306609552089888599647576358173294804494756496539839851262917928624647604 j.val
  caps := ![cap_adv320B1Span3p53_0_0,cap_adv320B1Span3p53_1_1,cap_adv320B1Span3p53_1_3,cap_adv320B1Span3p53_0_1,cap_adv320B1Span3p53_4_4,cap_adv320B1Span3p53_0_3,cap_adv320B1Span3p53_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p53_4_0 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 2957164746141342767654938542370878883336689126546461623869624567119841616670780785676988714844479549104788702879331982938513901579718032497800060731743123033291361786758210452390634823958983117197261036157202665988148297161797053494507697799209090 (-1015857472543579019259/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_4_1 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3357289631428162554347608705469028491441828879642725311202397328970967408684489715498937072532995103517748391949143051839594530828618610052332963853444185782211958097067645855126600491953702938780698103238581997883027554393715109261072716744687744 (-1933408019429701727097/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_4_2 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3417319942082183037065930654116996463646199055240252508482144599085632914837834032622980364390857268016744923798322204542543880634746046228373484785097476887478850338235327272539912556079734228009194885731967064964789559064743609856250171988938882 (-196797847540234848831/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_4_3 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3293144791212015813543633415502472988440191712986504100379751967819192860184038643186690291037090098042630526306255416627785869655652279505370125865310505874651755604493904976532293631689548309518262844166748275952938828365385296112370349511204994 (-948234035359756953/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p53_4 : ChartTree 13 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p53_4_0)
        (.leaf leaf_adv320B1Span3p53_4_1))
      (.leaf leaf_adv320B1Span3p53_4_2))
    (.leaf leaf_adv320B1Span3p53_4_3)

private theorem support_adv320B1Span3p53_4 : ∀ j, ((model_adv320B1Span3p53_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p53_4_0_valid : leaf_adv320B1Span3p53_4_0.Valid model_adv320B1Span3p53_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p53_4_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_4_1_valid : leaf_adv320B1Span3p53_4_1.Valid model_adv320B1Span3p53_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p53_4_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_4_2_valid : leaf_adv320B1Span3p53_4_2.Valid model_adv320B1Span3p53_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p53_4_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_4_3_valid : leaf_adv320B1Span3p53_4_3.Valid model_adv320B1Span3p53_4 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p53_4_3 (by decide +kernel)

private theorem valid_adv320B1Span3p53_4 : tree_adv320B1Span3p53_4.Valid model_adv320B1Span3p53_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p53_4_0_valid,leaf_adv320B1Span3p53_4_1_valid⟩,leaf_adv320B1Span3p53_4_2_valid⟩,leaf_adv320B1Span3p53_4_3_valid⟩

theorem middlePrimal_replay_adv320B1Span3p53_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p53_4.orders model_adv320B1Span3p53_4.signs := by
    simpa only [model_adv320B1Span3p53_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p53_4.orders model_adv320B1Span3p53_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p53_4.orders model_adv320B1Span3p53_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p53_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p53_0_0_valid
    · exact cap_adv320B1Span3p53_1_1_valid
    · exact cap_adv320B1Span3p53_1_3_valid
    · exact cap_adv320B1Span3p53_0_1_valid
    · exact cap_adv320B1Span3p53_4_4_valid
    · exact cap_adv320B1Span3p53_0_3_valid
    · exact cap_adv320B1Span3p53_0_4_valid
  have hExtra : model_adv320B1Span3p53_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p53_4.extra.bound := by
    simp only [model_adv320B1Span3p53_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p53_4.signs i (model_adv320B1Span3p53_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p53_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p53_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p53_4 valid_adv320B1Span3p53_4
private def model_adv320B1Span3p53_5 : ChartReplay 128 13 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1202370341479776750201865874849399620389459363199560092185438087838974232896308202011187752538571038211141998974060641234457128247842338394663539585589349037913169106849086190242241722046961280771926346101211139617078384634442695292839119511634605821496412910354256306609552089888599647576358173294804494756496539839851262917928624647604 j.val
  caps := ![cap_adv320B1Span3p53_0_0,cap_adv320B1Span3p53_1_1,cap_adv320B1Span3p53_0_1,cap_adv320B1Span3p53_4_4,cap_adv320B1Span3p53_0_3,cap_adv320B1Span3p53_1_3,cap_adv320B1Span3p53_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p53_5_0 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 2957164746141342767654938542370878883336689126546461623869624567119841616670780785676988714844520529877614991677827367604825016164756050874787621801219030155496693237752621926225272849654072475103308842228439631454218102882845181574022881236000898 (-2031714939614773041/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_5_1 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3357289631428162554347608705469028491441828879642725311202397328970967408684487053877876590584637805389563268117594921470334205031380239555890013272689169036478623307051551820586773798283826064346446412938173090486248297634731886515828204202164352 (-386681601889270760613/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_5_2 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3417319942082183037065930654116996463646199055240252508482144599085632914837834032622980364390857268016744923665985238522779161901789911703557557011342099852462946138470761154300375205432510415416382966101581978561632898887169657993599692313235586 (-491994618403993807059/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p53_5_3 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3293144791212015813543633415502472988440191712986504100379751967819192860184038016944202622177269786011627097068579322531316345285960898651926987607109753798935493588541585710136670579844651004111330448967295608641291616090312711403660400025591938 (-379293612747756243/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p53_5 : ChartTree 13 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p53_5_0)
        (.leaf leaf_adv320B1Span3p53_5_1))
      (.leaf leaf_adv320B1Span3p53_5_2))
    (.leaf leaf_adv320B1Span3p53_5_3)

private theorem support_adv320B1Span3p53_5 : ∀ j, ((model_adv320B1Span3p53_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p53_5_0_valid : leaf_adv320B1Span3p53_5_0.Valid model_adv320B1Span3p53_5 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p53_5_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_5_1_valid : leaf_adv320B1Span3p53_5_1.Valid model_adv320B1Span3p53_5 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p53_5_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_5_2_valid : leaf_adv320B1Span3p53_5_2.Valid model_adv320B1Span3p53_5 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_5) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p53_5_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p53_5_3_valid : leaf_adv320B1Span3p53_5_3.Valid model_adv320B1Span3p53_5 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p53_5) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p53_5_3 (by decide +kernel)

private theorem valid_adv320B1Span3p53_5 : tree_adv320B1Span3p53_5.Valid model_adv320B1Span3p53_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p53_5_0_valid,leaf_adv320B1Span3p53_5_1_valid⟩,leaf_adv320B1Span3p53_5_2_valid⟩,leaf_adv320B1Span3p53_5_3_valid⟩

theorem middlePrimal_replay_adv320B1Span3p53_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p53_5.orders model_adv320B1Span3p53_5.signs := by
    simpa only [model_adv320B1Span3p53_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p53_5.orders model_adv320B1Span3p53_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p53_5.orders model_adv320B1Span3p53_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p53_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p53_0_0_valid
    · exact cap_adv320B1Span3p53_1_1_valid
    · exact cap_adv320B1Span3p53_0_1_valid
    · exact cap_adv320B1Span3p53_4_4_valid
    · exact cap_adv320B1Span3p53_0_3_valid
    · exact cap_adv320B1Span3p53_1_3_valid
    · exact cap_adv320B1Span3p53_0_4_valid
  have hExtra : model_adv320B1Span3p53_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p53_5.extra.bound := by
    simp only [model_adv320B1Span3p53_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p53_5.signs i (model_adv320B1Span3p53_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p53_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p53_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p53_5 valid_adv320B1Span3p53_5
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
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p53_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p53_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p53_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p53_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p53_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p53_5 p ha hb X h

#print axioms solution
