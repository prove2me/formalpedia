-- Prove2me | solution 1 for Hlawka320.advB1Span3p40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:41:46.25107+00:00
-- url     : https://prove2.me/submissions/6decc100-55f3-4a53-ac80-adbdffc7c6e5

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
private def cap_adv320B1Span3p40_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_0_valid : cap_adv320B1Span3p40_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_1_valid : cap_adv320B1Span3p40_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_2_valid : cap_adv320B1Span3p40_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_3_valid : cap_adv320B1Span3p40_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_4_valid : cap_adv320B1Span3p40_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_5_valid : cap_adv320B1Span3p40_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_0_6_valid : cap_adv320B1Span3p40_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p40_0 : ChartReplay 128 59 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1981038615527593754867283918907831437282018229445210778459137657077283376465592974616891266352111350746013666297966362143929075924765904651416840071434983133224999005680406575738021275922150476504389039894628080068667631763194029981581793090834703901092979867180157216638093517898091299292690370823518674992287001464440237142772510084243005737534496311767010309866332124634528698654893160272718650421612620259296674052887577077731438166595803931066385820878983672020516017174363368680781776895958929640888125507301212242244551889468438116345974805378364112512079129459101452826740194316398033062100835506995394381974934059493347554496129334141418596678003589802632665613380288923269004066387806978791775914034788533641934798814005263025161267995053449535697527507772685148607989258749532874328545390414992109611370073273710693124532489502023603315251197950499720414068789217447155765492019207486108281470912351376536778188642534829737520666021942050254915574088596805295593568999093507824372687701961379306547262173239578814129974505190459272976618888094769016713826756419831284791623463006794799662338305482561231394233744591062884340562483888052925038407193157030703924544982868248171716126661097079885701028924331646975520935524388803978262323367879304630188578361105731929528633417960474369684579338291264156615343314412877857989522083152196718764416699515606094925958452763542082209992812826369686195045453589249737434397786327354954262553961775161005700683819793010494396898561747215023090295092556243056536972969137327724 j.val
  caps := ![cap_adv320B1Span3p40_0_0,cap_adv320B1Span3p40_0_1,cap_adv320B1Span3p40_0_2,cap_adv320B1Span3p40_0_3,cap_adv320B1Span3p40_0_4,cap_adv320B1Span3p40_0_5,cap_adv320B1Span3p40_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p40_0_0 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2403048996010907692083553577039611228752997040496667856879130945018335982516721708429428763875322995341620782406650567456608730780687801389341280691008433996142328478047978909329598154490801663683436963223106906606873051665828602145064119141539969 (-506874525003572696763/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_1 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1949745158852918546806452915520828991981262245989913890161328069560623019624386437902451195621222078932685730945901175317771921069471155623928197664032715834609852602629388162875190232939642510018553100893340295395292426564503681946550199962898561 (-2014656065343388956753/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_2 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1995105030299730937442400187136254311760921232524752776692589980806750745941352963407309039603940933102468665542187017457158272831882465486778321820082126212167044099510999009702396160650336450266662345543655215131395371996453451206227814214684801 (-2035397850407607366093/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_3 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1445653478124301382828850037402249432589977801562076711354753354396883805283794063627778324286349583048229878251331408382860295183566719277947530782361840642227765008448211402478527940396224561549201697851548067330663123061439308775714467228799232 (-1959239528794701920661/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_4 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1821368143059712395410485474778901098289075428852521626677926358254403764759367452395983823565833906403634307183145612609330185237259430863696209700971721009768600253537105040771682216014055849573263342255373331666383242758049476375679210178764930 (-2041236041378819992749/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_5 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2225667908648663242470940137237974143974885318163735970929867793684910662431843860112129769831377462065440133712741102040183522412814958723040326100055513710008266044477757276978027929263140390098840969291618732072710657278290735513428925090070786 (-250666066803613821447/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_6 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1356167291853828013157556633928927180479078279535857457640836399523357149536385468128517744255550540465855022650045490155344381990227600261989680892431062367450323999395800796950607551647666162381085215545338537813710899286223115224527717025956101 (-102106604090547714867/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_7 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1525959449477376218609097150931331398838876252513063535213054963082978208090039547707594592672995708944939398459305250679753183838154739721161075678222231836051050718085964299466173808030689666698240025434845816571485038253550949819467907522101505 (-2042279264936286295011/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_8 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1317237548215616619051896901903713690914090899269538233011911542073720464666533044145916804556389767768534861788994485348790227037090702969840396255942997418487568846061974997401708435805102152213973281116915816084783484282311845881570246870605953 (-81516063304378555797/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_9 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2048118063218018460890639032799531589216559441434346357152877198276990629501440949325419485604580471474963137811426527013179375178156711080889717686015751582001145933829002422403668804402832014345577716595368130974620411625931263758864782038818946 (-1960188379144317876231/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_10 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2731887753905555554951021936678415456174410351944699358726700729763470672390404322025423193889566182752462021698096955029243504620666898611541058428610299896261554007025458196592803430387102624027732546281824420653802518973440661739365510661611649 (-393877682959462936383/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_11 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2598643243857935281086204152977898685770590946457182120174521707254691456137656709821377207150629535973194906554122525871211082158562055855085761947913490394441252796703221258288524198658829367362870913982503388535228370768604223415546813000786050 (-1996757505481113352473/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_12 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1927476178589335099775707399254761134217178813133099203419414956536996483207168585038441343697278967217495681057980245749782165549970043228301263234485562669985806987503669864562406611537495057041586855677792852262648333651603636047044468207038594 (-2022710419434950636901/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_13 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2147920371083303761223547109948552063536762582062178330038113970535959312287655808151373811147036146193938626535428964761958389609901878562574410230076406161382531663584012574966282984252262021073935484402427785677164423854071706896130949143126146 (-204265544639977078341/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_0_14 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 3417126517569767144334410089395241774571338437235018455951370023469413530642541838183940707141931961618444444668366460344917064790015790824831794330623627519379362398050464951073938625871281443130186855779734274539824645429522162694015155097309314 (-983933542341069537/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p40_0 : ChartTree 59 7 :=
  .split 2 false
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv320B1Span3p40_0_0)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p40_0_1)
          (.split 2 true
            (.leaf leaf_adv320B1Span3p40_0_2)
            (.leaf leaf_adv320B1Span3p40_0_3))))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B1Span3p40_0_4)
          (.leaf leaf_adv320B1Span3p40_0_5))
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv320B1Span3p40_0_6)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p40_0_7)
              (.leaf leaf_adv320B1Span3p40_0_8)))
          (.leaf leaf_adv320B1Span3p40_0_9))))
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p40_0_10)
          (.leaf leaf_adv320B1Span3p40_0_11))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p40_0_12)
          (.leaf leaf_adv320B1Span3p40_0_13)))
      (.leaf leaf_adv320B1Span3p40_0_14))

private theorem support_adv320B1Span3p40_0 : ∀ j, ((model_adv320B1Span3p40_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p40_0_0_valid : leaf_adv320B1Span3p40_0_0.Valid model_adv320B1Span3p40_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p40_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_1_valid : leaf_adv320B1Span3p40_0_1.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p40_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_2_valid : leaf_adv320B1Span3p40_0_2.Valid model_adv320B1Span3p40_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span3p40_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_3_valid : leaf_adv320B1Span3p40_0_3.Valid model_adv320B1Span3p40_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p40_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_4_valid : leaf_adv320B1Span3p40_0_4.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span3p40_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_5_valid : leaf_adv320B1Span3p40_0_5.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p40_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_6_valid : leaf_adv320B1Span3p40_0_6.Valid model_adv320B1Span3p40_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span3p40_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_7_valid : leaf_adv320B1Span3p40_0_7.Valid model_adv320B1Span3p40_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p40_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_8_valid : leaf_adv320B1Span3p40_0_8.Valid model_adv320B1Span3p40_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p40_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_9_valid : leaf_adv320B1Span3p40_0_9.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p40_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_10_valid : leaf_adv320B1Span3p40_0_10.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p40_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_11_valid : leaf_adv320B1Span3p40_0_11.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p40_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_12_valid : leaf_adv320B1Span3p40_0_12.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p40_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_13_valid : leaf_adv320B1Span3p40_0_13.Valid model_adv320B1Span3p40_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p40_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_0_14_valid : leaf_adv320B1Span3p40_0_14.Valid model_adv320B1Span3p40_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_adv320B1Span3p40_0_14 (by decide +kernel)

private theorem valid_adv320B1Span3p40_0 : tree_adv320B1Span3p40_0.Valid model_adv320B1Span3p40_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p40_0_0_valid,⟨leaf_adv320B1Span3p40_0_1_valid,⟨leaf_adv320B1Span3p40_0_2_valid,leaf_adv320B1Span3p40_0_3_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p40_0_4_valid,leaf_adv320B1Span3p40_0_5_valid⟩,⟨⟨leaf_adv320B1Span3p40_0_6_valid,⟨leaf_adv320B1Span3p40_0_7_valid,leaf_adv320B1Span3p40_0_8_valid⟩⟩,leaf_adv320B1Span3p40_0_9_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p40_0_10_valid,leaf_adv320B1Span3p40_0_11_valid⟩,⟨leaf_adv320B1Span3p40_0_12_valid,leaf_adv320B1Span3p40_0_13_valid⟩⟩,leaf_adv320B1Span3p40_0_14_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p40_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p40_0.orders model_adv320B1Span3p40_0.signs := by
    simpa only [model_adv320B1Span3p40_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p40_0.orders model_adv320B1Span3p40_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p40_0.orders model_adv320B1Span3p40_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p40_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p40_0_0_valid
    · exact cap_adv320B1Span3p40_0_1_valid
    · exact cap_adv320B1Span3p40_0_2_valid
    · exact cap_adv320B1Span3p40_0_3_valid
    · exact cap_adv320B1Span3p40_0_4_valid
    · exact cap_adv320B1Span3p40_0_5_valid
    · exact cap_adv320B1Span3p40_0_6_valid
  have hExtra : model_adv320B1Span3p40_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p40_0.extra.bound := by
    simp only [model_adv320B1Span3p40_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p40_0.signs i (model_adv320B1Span3p40_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p40_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p40_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p40_0 valid_adv320B1Span3p40_0
private def cap_adv320B1Span3p40_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_1_valid : cap_adv320B1Span3p40_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_6_valid : cap_adv320B1Span3p40_1_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_9 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_9_valid : cap_adv320B1Span3p40_1_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_9) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_10_valid : cap_adv320B1Span3p40_1_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_10) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_11_valid : cap_adv320B1Span3p40_1_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_12 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_12_valid : cap_adv320B1Span3p40_1_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_12) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_13_valid : cap_adv320B1Span3p40_1_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_13) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_14 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_14_valid : cap_adv320B1Span3p40_1_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_14) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_15_valid : cap_adv320B1Span3p40_1_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_15) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_16 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_16_valid : cap_adv320B1Span3p40_1_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_16) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_17_valid : cap_adv320B1Span3p40_1_17.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_17) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_18 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_18_valid : cap_adv320B1Span3p40_1_18.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_18) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_19 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3864823424833/5000000000000:ℚ),(14375117/50000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_19_valid : cap_adv320B1Span3p40_1_19.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_19) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p40_1_20 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(5028893/20000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p40_1_20_valid : cap_adv320B1Span3p40_1_20.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p40_1_20) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p40_1 : ChartReplay 128 161 21 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2540919419177737820197634435941180536647204957262492652740284708896871371656347179106624212613629584762823915958563698087718192362735917166645664819652916716596385148323499154253691184350586322441501835237766146579900538832839331409209380506221829214807462702049501184887742487179771977597155558828827820148424619816413300576871249371935811693446300520354591124401446649095774818600939218019111236016778708474695448608047123159105631285971525659787787501057764242146263831291120748740056708296599829483331337691721280060962980048679592614175364252174303643683148568891643832526140747298041052434127791555456835382496509382437026113625576070104227911343144117771060778082014235342928009368354226296510484398923022441695241678624275323475502362415315388132797021049607795697280423195144591342934245600487167538911673543895805586701457467718100337704074415507727499124885611826492249892090328106418174448975021841688004110032434146843547575202631785306003176719863682437888658375955641732590173971389315379526223167149985281680255745376246077821763130743293422805198769064502697026425302843022062477855174005504866306857096758305517156718405064525586251969531736039603085411874553041758358434502324723334505463573818000071752859250820603215732323625967541666309230918948547048135691860200426828030613167983590924696989432628037142350928041381091329564864522495456802619696620686203465900449962468882895301003228350797224774302477686685972846384054939425974949442392655480011666534356255953813504786746404472909417704380452721140744292728289607832129835342828045044797774270611848584342837993970489596316693836337795986152871916589141702872966736338678514835410810843059541089373422052197787129692511816197362130400276551295804586596191321123519580963860595486410818339857026298374912562701690273346094440471377940856579181840125120691695041855513797710423384981082130176980974836878707062509520175948239282237087999460359462154486006829881028107648129916585812373470199587017173326529399514233933600586544703835029851969138816634498154162896682927541747893395856857467477087923191060619893672385995286098687984605603345334499461834245528537958545108135217884832109290174851218202940085939473498919576244520828621482501658565430738321361694559493611503602585791795187990868903251944834968403678964493061673956440097299322187063467168705063379668553688544761438248890891728178244456992940643570582497104196037023263984709520377686066414289034319817087213767696231017093873895260937754826824043430494724294085238234316533593020293997761205458159381388617985158447470196716313691680172808890253841087728129814189498035048175658867624427644635876742762759119310238881108538010166604156120950557242998021321032961660722371057296567286141606259704859260138778982143481575893137583029504775578431460224179365520701577408756861368859465944783840185891662085080174666584169611756269156655246429094879730558928524490594301646220030513749601496588154397410254354055581048702179491923459203912414803781853429287163157926951629442471540358768380502579319606735236195367842217862515368823816972987747420716426016716137081274743435100354793664335375268956403481017159464543631301627257487115958932686010248827704023301399821275285365388698965344233959710266577053726254658134367489856560052956950811172718005603072916549533039691315062509776679289334420603989646964291006635419221824340397900360227863468119104022805574165103309807900054858373946106220512875406715059659059114734669282091637758363897802983014663270508507859708620523056946181429305665147076071315169257430067565964889674540073925911102304515908132425757379801279461957571713734618097260884218513179244848262429735303747148438142075010824192477553746172813640428680628467549109611804278856173483032572739944010842894534248102709024770023367806659168658230523158787201501167806868416655121629364665327190795577158540406851630835076681742426342283382452349641516897315085553878969501372111890442154120716773973239166540273649430301557888102110523810249942672183042729410020135425588959005043826764315694646808603811450119211900190346063145977414763176965377471516987223365122582391103669405546423143650998499302090365422485 j.val
  caps := ![cap_adv320B1Span3p40_0_0,cap_adv320B1Span3p40_1_1,cap_adv320B1Span3p40_0_1,cap_adv320B1Span3p40_0_3,cap_adv320B1Span3p40_0_2,cap_adv320B1Span3p40_0_5,cap_adv320B1Span3p40_1_6,cap_adv320B1Span3p40_0_6,cap_adv320B1Span3p40_0_4,cap_adv320B1Span3p40_1_9,cap_adv320B1Span3p40_1_10,cap_adv320B1Span3p40_1_11,cap_adv320B1Span3p40_1_12,cap_adv320B1Span3p40_1_13,cap_adv320B1Span3p40_1_14,cap_adv320B1Span3p40_1_15,cap_adv320B1Span3p40_1_16,cap_adv320B1Span3p40_1_17,cap_adv320B1Span3p40_1_18,cap_adv320B1Span3p40_1_19,cap_adv320B1Span3p40_1_20]
  extra := asRow 0 0

private def leaf_adv320B1Span3p40_1_0 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2451762670342006951890154586171349743993817800662242932260197768258063310595165606016227153834358875213275279849270794789307870625364601886220571987152664141322658309996215687564897341773036184660353544709622177600206536486638228903322754435653761 (-1015101988809497848773/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_1 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1837166622771058059233699324784822673077699809612510937600172126336461044568508093101088793908825365785340967519672188876771460327706461935102870224959286528567048243730024074537976469967120268968797996310574021581437611761680699188861584791113986 (-40443111941795697/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_2 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2213131390341564755820133368126243238653632702324709694402497953716539814546643750024278462419593985136646237793880712120803080074135709298167076038744408779840169787332920213899834705637566514532641712341439936099473837203459181009872951569514756 (-1002826381173899092371/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_3 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2120582579832683446878563092260142357364878214096593948609827555064312234251714732379905767601260541129610441810136097537748539017202991126450768124353003437921090460263235883281535020446520963049475504027889009448629120043515043808759625221488901 (-2014812226969716333987/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_4 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2508254010476571717624902501193888063258368259617456945298493076015112989861015806759640640502587679167628970101735998796804921720038950065863743699725091540001548457130068881512943342894747094660101713101200482762151016855590346025381943550947590 (-398001469598240232453/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_5 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2278774189581286005892049247050186802373403736689398691772463627672569920194915011556839713389484796048505841913409033917280491614146490758283178267822487612415832288138435423527802724521415366100553708614322039483048598914917782479486792629309573 (-31033107953992426257/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_6 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1902423380440819340843119820576956248342110947422317520762658637797525673651429174644189175662577531749076408666439663184650259442182748840372154833176502459969890578633133915322753450387983692831851339904747759472065898298941844156291491143430273 (-20169092011066521/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_7 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1167823754341547373630074694690376300659242082755306554161626754411740224211418255723176056550781721246751590879802632234561813933466860242813721451256809854162592808334199771549020331315806065787747505140644729213318819636750356718408435549028610 (-1015205435710426905717/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_8 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1978388474398089374574893091118365619484459946795166255863565328807135966153267649681675779549259581167076514568118446319079181459191802885933176562276134024821419973383983548289806951230758872771176313120212402449397822029415593003819757942735108 (-2004273700835632696641/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_9 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1630290980099264224460663787245508838990029729793420840850755602289079193780121225751428299275784537986724957372399563790976288610870189434357940074312052814925938103638262873958127054337981222079804440173875144565703046215910929657149908289273986 (-2014100462758262691849/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_10 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2717713743163488284525477628719311781652080590275047223263141964096987041094902735533840673104969258527937876927573822742333755255196697079296738144312064017402591345389911577975404275338198097159046372889859050122300221561974845935124728391635073 (-2032911292320731371641/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_11 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2753967763681987877628521987546164450460092312253238450082818747365171424951418704483703454003611065015349787167852415215761203276289383094351999863229370560116691231811331973547890202635396570705363532321968185746514115661556449354942494406926465 (-2016059542496021663973/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_12 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1778006227531214107686478451071654929646221722191883000555466529208389473399726881019437004375338779995416996190082851633832093426034257761894309518009610961450174540553914930144730848969004698598085166065922290084942644041361708480354412712681730 (-1009951954389723075861/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_13 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1488207105278264353381785033389104642688969363382152526643567528463326104521203807827090407116857573938978676551950358503069394199382541922716040172941680201326461995756201665055557477763023087579830728815406706170141933264996266042833610236293378 (-2029378754052771276021/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_14 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1474549032152941182130218302454638770194486272553800404954557634258628176957150018289415097470017434936237555795427889340376767165826732968493328918314754348881708502557704645615671595456649448029719165503009980128834336435282195503338664734007554 (-204098791452741878703/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_15 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1617517877514455493041915704916401787431369974520690288411040516306033836736062007141896563036159721322027416326556800262216994149293345777422008705440403264843435331377537752593804300767221730406087160737894043801404930560833148631713268056305924 (-100973422820235529389/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_16 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1441349014338563874181749071384620438499404813626957405942192863146351523629706474868848056970161242474872228173386791571145920918326642603421036150547013105937257045801235510814835723664232228208900811016215518875566662524023227999094434249072769 (-253804839106453073589/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_17 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1090003910494681694146819517782156061257847982202746338996898281654455060495978747115270730830306603458997888456965234301135356364878052663483070875377104501370406059810144723427340231914324228490549695983602909558511600598100266706677034264154241 (-408008298595541772591/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_18 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1762678702386122089067761056691573940813299843789113366953651984327215294421609703000778541029505474972698914451960525257095942365552405098939577515756244070571104344488671670164267984094134686943815791823645253332094035363650750691157253715316865 (-101615404181108748867/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_19 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2162727348304798524389038119777016059983708027963764919361478570853560065276216921084631450621887171109884535031625270138046894536559394445714615004103428946197460823568690499872128548377571974232623614129668224451285931115288900721136242052530434 (-8155753574336862153/2000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_20 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1276631945012516058114520738364353878708606991622940231249851791033478683041972943934859278754053465469821801789120129669377860193668364782799597179205887406757068369555598245377667827358191285917464791414811800655939535642722279344829827737915652 (-2036392133819641784289/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_21 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2454480485302827209944215055865019304085341435270578409602857128537233627098952504866612005729579783882742159269559119897480924025407775453402754535054056041430983052635951694117654170002063214148223300157381786042114512385360851829592342628225154 (-25269562166619306369/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_22 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2437734470321796987612719176664279212385718679302381353483233835916576532499612895049375963083591985862905331732086421844211222021509024447965158257001309912418805463850387403053310360214354441761622183806644188148962366186266321807498569253625985 (-248662752411902336097/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_23 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1743553925350024397879876361407922726297080820373203062350584135261550149831764396365351809805590816228841852384186103686537251227453634649082346868169778441921392841118202116090518817166154824806094590881784504369586681862948414818132814024769665 (-2039597947552478889651/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_24 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1455164150460098611295684188376947094468989272662364141997934086877330136489542304938469999283200239923890142107429517452303032571116560948153715208698685364287836347601997217030000331465021521592958128591075464523009125628539096713799880929075330 (-1014251822080500469911/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_25 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1142560444893630476571191007348594314369301006913967129022220189549612431517445471980871770278444519198273511960654765771726069951169149290478869553803086504290596758415343736879965576095412661598477702450413600950683355793815477082824801671901314 (-508889242631609933613/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_26 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1507995401844296173771259759927556681522450753376637619407434857723302488728117023947516886076686139963547238620643314089830235094705601058886384453036399819091761736840634969942022487707637009764091283251853444195614077179121028556344828937269378 (-202439908356922953579/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_27 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 976071116309662280599662851153311748548800616944345756673012124368556765701824109299250510117998023558270680373154005390529495787557886060927841964912266805453305266538413593143962861121452065516558130472970160571329398698128370636787062880141442 (-2037222062068602528873/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_28 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2119102645285623529356161937934866657727838914977096132346594722127983536558219628958758203976709212041407397318254081505114833714048652922465143483022793849149785633865791946156589630024071764474936850216734886877883579344049883069385764591845505 (-1985720614446800431071/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_29 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1779451858269649060144765643016951711240323870325033570454205641654173213559384962343769917098989482555520602328942403914940360613732246535757638859491318622904773971991640609044556933404070508261000162077168246847924363478815821058544876372566276 (-3981359110161847347/976562500000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_30 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2931608538950074808932472629500087674285788595998000622808045367261767399006315800042611761050779411161817107164880545186111826065119746413576419612940624906790572209795672864385154049275803691609600705482453469279098689104165641403484407656870018 (-2018913985857023795181/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_31 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2603318121054805928816510807179993324393902844349446653894881126666514761287324660671629505630570782207595113474424919431765526346636264777045406877807604550962661993838132435343403639679948843450476652214710920108434060442330367195012906559512705 (-12458624174618991339/3125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_32 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2216589380951366640213584789950697491814931185287703157787090655202220701180068344468308962196521726190566421783417338964252811525204289230678407134885797562573647526022381149620219475024281989109446458665610660685802605453697751415614386272927873 (-255255396872302519779/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_33 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 361781536933311703085675668324496672968554104486189110178214702678411286600076045459934658149880025899619071004582749328997187005580541379850710240265187091955484172415065130526716224361852163038006999220281207479924353901342650900702050481778817 (-7798925231099199/2000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_34 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1554881389047502503866302924234019856867049167967693914664828349909976719016615734465669742212287523813991019534758046630747070438541081090696364571838957486938621371706350268669916618686939567703734884663130556729436853163124208210202172523364482 (-1015203626605310040759/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_35 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 223911274201400989303822887447434083483463391085420227408223650482778652373313463090901596414040284067266991730331149657377171402786176103134265134884150224131905112849514774859710350864799733111026869639045158918069160572675909925445917964972161 (-100152183124021498749/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_36 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2718371297946137479900225820348551619568089516955240367175182394595948433845840019653700650337846081744044478195592847644962976174794279172382993193145745171582080672730471772956860075812668718003368176404487996860747651545441951028226841271816322 (-2016610704180614032887/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_37 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2421796587433713779803121307885172512468850801326316073187703902199335505803465292846255093392120722667008344334780875101893720786677988364705815735271347466396697100227493306122124901112709475343083519801227723269642810509905203044360078834466946 (-20062744361972067/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_38 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1676505659740054524704896229265346734484821416736559613823293551296390658804911746456301224770433185603181246038650986871986562203201573953890823626692441598941590929868391198262043084853955979448123261882405133145928416608985696090191048560234626 (-20336234908994612247/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_39 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 801305245045538847118184607516152851801108929235024224778377154768759034754627439099389313715199472156464372820996414517392535289391763611200859486293138137587240685307208992081533480835885308617650062217509450559406813101093149710080656869507330 (-254845163893859060409/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_40 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 12153368665101984125715016335900093454166338151785345074720309843173923528950344667296694450154072109855269816313607350739302332381252097708770698504903677931705907760520428626089824746009098458996444203985769226839600459369418992534136858996866 (-1009897628786734773/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_41 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2452325622669889573094282955877834401054565363228065109863711968706565257132188682247049232865728730294440339244131689991933353928806472690544287594353858089545986192693387807065278155889926221992207649552481069881350271283535907337493309474226305 (-5027661250348611/1250000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_42 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 1342876740930255355984295846542240528712712116599263700755706959882615383067055134303071127314574791447156551285016481038067452996695934250580411354465212214750412726380990682424252525157831016514965968113916763265056135412586243990188211220099201 (-496396455976886419983/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_43 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2507374197228470559339757983379104998084287130484283699130590179033533504210588003742745197763568443992368044159765808972645568372307258514308996360362612941429930485931668604595024537205403009513992882225366223468558281574391164416419450809151618 (-999826810609475073/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_44 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 657251571039044052457332334905282686461796564863852033910297872165333096420602233225606829011882844814580270798771059617973217994294980253908035332686736226485395068646841520568071324631887174430335342235759148515922953426501431495804763298058500 (-253517712117358675869/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p40_1_45 : ReplayLeaf 161 21 := (decodeReplayLeaf 16 2044169843312744544623765891375698637384800496443756352049631697814424021015934368512526490645092907154660466783738289644945098846164264272489798905126650487157210631915145141414157021322806298427845249333091825046387201445649332639239146599932033 (-992712879179899308729/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p40_1 : ChartTree 161 21 :=
  .split 1 false
    (.split 2 true
      (.split 0 false
        (.leaf leaf_adv320B1Span3p40_1_0)
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv320B1Span3p40_1_1)
            (.leaf leaf_adv320B1Span3p40_1_2))
          (.leaf leaf_adv320B1Span3p40_1_3)))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p40_1_4)
        (.leaf leaf_adv320B1Span3p40_1_5)))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p40_1_6)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p40_1_7)
              (.leaf leaf_adv320B1Span3p40_1_8)))
          (.leaf leaf_adv320B1Span3p40_1_9))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv320B1Span3p40_1_10)
              (.leaf leaf_adv320B1Span3p40_1_11))
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p40_1_12)
                (.split 2 false
                  (.leaf leaf_adv320B1Span3p40_1_13)
                  (.leaf leaf_adv320B1Span3p40_1_14)))
              (.split 1 false
                (.leaf leaf_adv320B1Span3p40_1_15)
                (.split 0 false
                  (.leaf leaf_adv320B1Span3p40_1_16)
                  (.leaf leaf_adv320B1Span3p40_1_17)))))
          (.split 0 false
            (.leaf leaf_adv320B1Span3p40_1_18)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p40_1_19)
              (.leaf leaf_adv320B1Span3p40_1_20)))))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p40_1_21)
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv320B1Span3p40_1_22)
                (.leaf leaf_adv320B1Span3p40_1_23))
              (.split 1 false
                (.leaf leaf_adv320B1Span3p40_1_24)
                (.split 2 true
                  (.leaf leaf_adv320B1Span3p40_1_25)
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p40_1_26)
                    (.leaf leaf_adv320B1Span3p40_1_27)))))
            (.split 0 false
              (.leaf leaf_adv320B1Span3p40_1_28)
              (.leaf leaf_adv320B1Span3p40_1_29))))
        (.split 1 true
          (.leaf leaf_adv320B1Span3p40_1_30)
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv320B1Span3p40_1_31)
                (.split 2 true
                  (.leaf leaf_adv320B1Span3p40_1_32)
                  (.leaf leaf_adv320B1Span3p40_1_33)))
              (.split 1 false
                (.split 2 false
                  (.split 2 true
                    (.leaf leaf_adv320B1Span3p40_1_34)
                    (.leaf leaf_adv320B1Span3p40_1_35))
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p40_1_36)
                    (.leaf leaf_adv320B1Span3p40_1_37)))
                (.split 2 true
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p40_1_38)
                    (.leaf leaf_adv320B1Span3p40_1_39))
                  (.leaf leaf_adv320B1Span3p40_1_40))))
            (.split 1 false
              (.leaf leaf_adv320B1Span3p40_1_41)
              (.split 2 true
                (.split 0 false
                  (.leaf leaf_adv320B1Span3p40_1_42)
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p40_1_43)
                    (.leaf leaf_adv320B1Span3p40_1_44)))
                (.leaf leaf_adv320B1Span3p40_1_45)))))))

private def supportIndex_adv320B1Span3p40_1 {n : ℕ} (start : ℕ) (h : start+n≤161)
    (j : Fin n) : Fin 161 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span3p40_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span3p40_1.support (supportIndex_adv320B1Span3p40_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p40_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span3p40_1.support (supportIndex_adv320B1Span3p40_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p40_1_through161 : ∀ j : Fin 33, ((model_adv320B1Span3p40_1.support (supportIndex_adv320B1Span3p40_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p40_1 : ∀ j, ((model_adv320B1Span3p40_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span3p40_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span3p40_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span3p40_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span3p40_1_through128 a
    rwa [hEq] at hValid
  by_cases ht161 : j.val<161
  · let a : Fin 33 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span3p40_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span3p40_1_through161 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span3p40_1_0_valid : leaf_adv320B1Span3p40_1_0.Valid model_adv320B1Span3p40_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p40_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_1_valid : leaf_adv320B1Span3p40_1_1.Valid model_adv320B1Span3p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_adv320B1Span3p40_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_2_valid : leaf_adv320B1Span3p40_1_2.Valid model_adv320B1Span3p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span3p40_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_3_valid : leaf_adv320B1Span3p40_1_3.Valid model_adv320B1Span3p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span3p40_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_4_valid : leaf_adv320B1Span3p40_1_4.Valid model_adv320B1Span3p40_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p40_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_5_valid : leaf_adv320B1Span3p40_1_5.Valid model_adv320B1Span3p40_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p40_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_6_valid : leaf_adv320B1Span3p40_1_6.Valid model_adv320B1Span3p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p40_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_7_valid : leaf_adv320B1Span3p40_1_7.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p40_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_8_valid : leaf_adv320B1Span3p40_1_8.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p40_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_9_valid : leaf_adv320B1Span3p40_1_9.Valid model_adv320B1Span3p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p40_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_10_valid : leaf_adv320B1Span3p40_1_10.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p40_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_11_valid : leaf_adv320B1Span3p40_1_11.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p40_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_12_valid : leaf_adv320B1Span3p40_1_12.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p40_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_13_valid : leaf_adv320B1Span3p40_1_13.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p40_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_14_valid : leaf_adv320B1Span3p40_1_14.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B1Span3p40_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_15_valid : leaf_adv320B1Span3p40_1_15.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p40_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_16_valid : leaf_adv320B1Span3p40_1_16.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p40_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_17_valid : leaf_adv320B1Span3p40_1_17.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p40_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_18_valid : leaf_adv320B1Span3p40_1_18.Valid model_adv320B1Span3p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p40_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_19_valid : leaf_adv320B1Span3p40_1_19.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p40_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_20_valid : leaf_adv320B1Span3p40_1_20.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p40_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_21_valid : leaf_adv320B1Span3p40_1_21.Valid model_adv320B1Span3p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span3p40_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_22_valid : leaf_adv320B1Span3p40_1_22.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p40_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_23_valid : leaf_adv320B1Span3p40_1_23.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p40_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_24_valid : leaf_adv320B1Span3p40_1_24.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p40_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_25_valid : leaf_adv320B1Span3p40_1_25.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p40_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_26_valid : leaf_adv320B1Span3p40_1_26.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p40_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_27_valid : leaf_adv320B1Span3p40_1_27.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p40_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_28_valid : leaf_adv320B1Span3p40_1_28.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p40_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_29_valid : leaf_adv320B1Span3p40_1_29.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p40_1_29 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_30_valid : leaf_adv320B1Span3p40_1_30.Valid model_adv320B1Span3p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p40_1_30 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_31_valid : leaf_adv320B1Span3p40_1_31.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p40_1_31 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_32_valid : leaf_adv320B1Span3p40_1_32.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p40_1_32 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_33_valid : leaf_adv320B1Span3p40_1_33.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p40_1_33 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_34_valid : leaf_adv320B1Span3p40_1_34.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p40_1_34 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_35_valid : leaf_adv320B1Span3p40_1_35.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p40_1_35 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_36_valid : leaf_adv320B1Span3p40_1_36.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span3p40_1_36 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_37_valid : leaf_adv320B1Span3p40_1_37.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span3p40_1_37 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_38_valid : leaf_adv320B1Span3p40_1_38.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span3p40_1_38 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_39_valid : leaf_adv320B1Span3p40_1_39.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p40_1_39 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_40_valid : leaf_adv320B1Span3p40_1_40.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p40_1_40 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_41_valid : leaf_adv320B1Span3p40_1_41.Valid model_adv320B1Span3p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p40_1_41 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_42_valid : leaf_adv320B1Span3p40_1_42.Valid model_adv320B1Span3p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p40_1_42 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_43_valid : leaf_adv320B1Span3p40_1_43.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false) leaf_adv320B1Span3p40_1_43 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_44_valid : leaf_adv320B1Span3p40_1_44.Valid model_adv320B1Span3p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_adv320B1Span3p40_1_44 (by decide +kernel)
private theorem leaf_adv320B1Span3p40_1_45_valid : leaf_adv320B1Span3p40_1_45.Valid model_adv320B1Span3p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p40_1_45 (by decide +kernel)

private theorem valid_adv320B1Span3p40_1 : tree_adv320B1Span3p40_1.Valid model_adv320B1Span3p40_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p40_1_0_valid,⟨⟨leaf_adv320B1Span3p40_1_1_valid,leaf_adv320B1Span3p40_1_2_valid⟩,leaf_adv320B1Span3p40_1_3_valid⟩⟩,⟨leaf_adv320B1Span3p40_1_4_valid,leaf_adv320B1Span3p40_1_5_valid⟩⟩,⟨⟨⟨⟨leaf_adv320B1Span3p40_1_6_valid,⟨leaf_adv320B1Span3p40_1_7_valid,leaf_adv320B1Span3p40_1_8_valid⟩⟩,leaf_adv320B1Span3p40_1_9_valid⟩,⟨⟨⟨leaf_adv320B1Span3p40_1_10_valid,leaf_adv320B1Span3p40_1_11_valid⟩,⟨⟨leaf_adv320B1Span3p40_1_12_valid,⟨leaf_adv320B1Span3p40_1_13_valid,leaf_adv320B1Span3p40_1_14_valid⟩⟩,⟨leaf_adv320B1Span3p40_1_15_valid,⟨leaf_adv320B1Span3p40_1_16_valid,leaf_adv320B1Span3p40_1_17_valid⟩⟩⟩⟩,⟨leaf_adv320B1Span3p40_1_18_valid,⟨leaf_adv320B1Span3p40_1_19_valid,leaf_adv320B1Span3p40_1_20_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p40_1_21_valid,⟨⟨⟨leaf_adv320B1Span3p40_1_22_valid,leaf_adv320B1Span3p40_1_23_valid⟩,⟨leaf_adv320B1Span3p40_1_24_valid,⟨leaf_adv320B1Span3p40_1_25_valid,⟨leaf_adv320B1Span3p40_1_26_valid,leaf_adv320B1Span3p40_1_27_valid⟩⟩⟩⟩,⟨leaf_adv320B1Span3p40_1_28_valid,leaf_adv320B1Span3p40_1_29_valid⟩⟩⟩,⟨leaf_adv320B1Span3p40_1_30_valid,⟨⟨⟨leaf_adv320B1Span3p40_1_31_valid,⟨leaf_adv320B1Span3p40_1_32_valid,leaf_adv320B1Span3p40_1_33_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p40_1_34_valid,leaf_adv320B1Span3p40_1_35_valid⟩,⟨leaf_adv320B1Span3p40_1_36_valid,leaf_adv320B1Span3p40_1_37_valid⟩⟩,⟨⟨leaf_adv320B1Span3p40_1_38_valid,leaf_adv320B1Span3p40_1_39_valid⟩,leaf_adv320B1Span3p40_1_40_valid⟩⟩⟩,⟨leaf_adv320B1Span3p40_1_41_valid,⟨⟨leaf_adv320B1Span3p40_1_42_valid,⟨leaf_adv320B1Span3p40_1_43_valid,leaf_adv320B1Span3p40_1_44_valid⟩⟩,leaf_adv320B1Span3p40_1_45_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p40_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p40_1.orders model_adv320B1Span3p40_1.signs := by
    simpa only [model_adv320B1Span3p40_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p40_1.orders model_adv320B1Span3p40_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p40_1.orders model_adv320B1Span3p40_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p40_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p40_0_0_valid
    · exact cap_adv320B1Span3p40_1_1_valid
    · exact cap_adv320B1Span3p40_0_1_valid
    · exact cap_adv320B1Span3p40_0_3_valid
    · exact cap_adv320B1Span3p40_0_2_valid
    · exact cap_adv320B1Span3p40_0_5_valid
    · exact cap_adv320B1Span3p40_1_6_valid
    · exact cap_adv320B1Span3p40_0_6_valid
    · exact cap_adv320B1Span3p40_0_4_valid
    · exact cap_adv320B1Span3p40_1_9_valid
    · exact cap_adv320B1Span3p40_1_10_valid
    · exact cap_adv320B1Span3p40_1_11_valid
    · exact cap_adv320B1Span3p40_1_12_valid
    · exact cap_adv320B1Span3p40_1_13_valid
    · exact cap_adv320B1Span3p40_1_14_valid
    · exact cap_adv320B1Span3p40_1_15_valid
    · exact cap_adv320B1Span3p40_1_16_valid
    · exact cap_adv320B1Span3p40_1_17_valid
    · exact cap_adv320B1Span3p40_1_18_valid
    · exact cap_adv320B1Span3p40_1_19_valid
    · exact cap_adv320B1Span3p40_1_20_valid
  have hExtra : model_adv320B1Span3p40_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p40_1.extra.bound := by
    simp only [model_adv320B1Span3p40_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p40_1.signs i (model_adv320B1Span3p40_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p40_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p40_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p40_1 valid_adv320B1Span3p40_1

private def model_adv320B1Span3p40_2 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p40_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 143559198849176637504052188023560132591644627950941597773639111543429262687715062461138761430302296123329835174167553515546189670175277234610513588880954289951046259393135477082316172865239800029107212377500570869761 (-15259439333553160637/3906250000000000000:ℚ) true)

private def tree_adv320B1Span3p40_2 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p40_2_0

private theorem support_adv320B1Span3p40_2 : ∀ j, ((model_adv320B1Span3p40_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p40_2_0_valid : leaf_adv320B1Span3p40_2_0.Valid model_adv320B1Span3p40_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p40_2_0 (by decide +kernel)

private theorem valid_adv320B1Span3p40_2 : tree_adv320B1Span3p40_2.Valid model_adv320B1Span3p40_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p40_2_0_valid

theorem middlePrimal_replay_adv320B1Span3p40_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p40_2.orders model_adv320B1Span3p40_2.signs := by
    simpa only [model_adv320B1Span3p40_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p40_2.orders model_adv320B1Span3p40_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p40_2.orders model_adv320B1Span3p40_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p40_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p40_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p40_2.extra.bound := by
    simp only [model_adv320B1Span3p40_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p40_2.signs i (model_adv320B1Span3p40_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p40_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p40_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p40_2 valid_adv320B1Span3p40_2

private def model_adv320B1Span3p40_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p40_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 143559198849176637504052188023560132591644627950941597773639111543429262687715062461138761430302296123329835174167553515546189574387995925931624421867099944534785650571998910540586993138725490610177372679940414889985 (-15259439333553160637/3906250000000000000:ℚ) true)

private def tree_adv320B1Span3p40_3 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p40_3_0

private theorem support_adv320B1Span3p40_3 : ∀ j, ((model_adv320B1Span3p40_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p40_3_0_valid : leaf_adv320B1Span3p40_3_0.Valid model_adv320B1Span3p40_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p40_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p40_3 : tree_adv320B1Span3p40_3.Valid model_adv320B1Span3p40_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p40_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p40_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p40_3.orders model_adv320B1Span3p40_3.signs := by
    simpa only [model_adv320B1Span3p40_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p40_3.orders model_adv320B1Span3p40_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p40_3.orders model_adv320B1Span3p40_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p40_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p40_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p40_3.extra.bound := by
    simp only [model_adv320B1Span3p40_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p40_3.signs i (model_adv320B1Span3p40_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p40_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p40_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p40_3 valid_adv320B1Span3p40_3

private def model_adv320B1Span3p40_4 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 127421299510975236144220663473267098083153382831906651931961092473347225275319709937531449115593405428744099012652712179190553615833162507221264068545351983 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p40_4_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3455589396009951645257839917729508736373279065411328064115916245384768066397362696839143432352008721639195588715780453390837350547993333721517337198485536633297646920984539554177731335540603675655735781250331368056593031543633634793857415939498018 (-124376078511725318817/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p40_4 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p40_4_0

private theorem support_adv320B1Span3p40_4 : ∀ j, ((model_adv320B1Span3p40_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p40_4_0_valid : leaf_adv320B1Span3p40_4_0.Valid model_adv320B1Span3p40_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p40_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p40_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p40_4 : tree_adv320B1Span3p40_4.Valid model_adv320B1Span3p40_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p40_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p40_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p40_4.orders model_adv320B1Span3p40_4.signs := by
    simpa only [model_adv320B1Span3p40_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p40_4.orders model_adv320B1Span3p40_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p40_4.orders model_adv320B1Span3p40_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p40_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p40_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p40_4.extra.bound := by
    simp only [model_adv320B1Span3p40_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p40_4.signs i (model_adv320B1Span3p40_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p40_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p40_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p40_4 valid_adv320B1Span3p40_4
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
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p40_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p40_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p40_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p40_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p40_4 p ha hb X h

#print axioms solution
