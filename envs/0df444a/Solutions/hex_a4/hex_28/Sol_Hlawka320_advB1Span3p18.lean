-- Prove2me | solution 1 for Hlawka320.advB1Span3p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:16:43.482735+00:00
-- url     : https://prove2.me/submissions/32780f62-46c5-4409-915c-23dd4ff4b6b1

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
private def cap_adv320B1Span3p18_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_0_0_valid : cap_adv320B1Span3p18_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_0_1_valid : cap_adv320B1Span3p18_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_0_2_valid : cap_adv320B1Span3p18_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_0_3_valid : cap_adv320B1Span3p18_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_0_4_valid : cap_adv320B1Span3p18_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_0_5_valid : cap_adv320B1Span3p18_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p18_0 : ChartReplay 128 67 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1235394125785081823192148914892335466014055175590274610535912104808660373519456268894376489290452956771073527595773375070191517217702084797183712509149994388697706920255796464857012859715982880543251576179537243536175387142110920526804060227041301541953771528709922495532854510584309415800230571178318814739962594638113181659692314573553706816262905345965975794638196150213706346528206896976758556525638876698006404332560790808391544024007983705971804003818474418903055637080668695849609699419356983417160331018796378028057423479788539446119596927258649145000881579439831349940723188359210008149579339237938650868828172392566377177359968020698722849008924234734888660953183703680206312604682686226011876336627170770247321155839663330401605690760073193033571983164963282960075244596156593266464474095447857012956597035436553714204477054345432617883478679163589825003156586648734069844132764486891487976144856054047548406764565653511682813672272618907647283491441548470825925702674191351037859556755863174514356874822413106542966125914706262209347796168678071833953661954842676393954339650820863679187573595786923043688271290437742812571440847677673866779264695991794985542145401311015701907196197010080523958876118583813926479771023262530861811059114422519697025610672586544572106049346138584265274408307270029349085173342849716340123378305177659264255243276756199640597463988758086543827776876444017993997221201195789417226003099283260843589336774889018855396636860353955744278988318040215678395974510808727266510930434026211257644859613942618922467530774558712019845860327027812653905156345177671572358408071168768698545720666016264373759373406463563829540357572200974227314908464329103300858897766953107949702803199987582775957603873 j.val
  caps := ![cap_adv320B1Span3p18_0_0,cap_adv320B1Span3p18_0_1,cap_adv320B1Span3p18_0_2,cap_adv320B1Span3p18_0_3,cap_adv320B1Span3p18_0_4,cap_adv320B1Span3p18_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p18_0_0 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 543248033388401152254770992181749933299462148417654977528349569741848991274286054665906535067625207481892640057910864849311893306701278764451921710674373605467602077957401452450065494409728056020294953230692961840219653082922459500230449800904960 (-1012007016550111603617/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_1 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 972991222955750362256899130297240297733060313954645691131873887335554044772517012183668732027100213536112096348753797326477126967964166231070359512302755153400829640070897276118145682059060444012801755992308385822295559589369739690868618841518210 (-2040576220778327609673/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_2 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 802095040098795761888392983680366785415124671781898709007948744124029813499008251691505910413460906217829099648293324667099341162553753772994636690314210943144653807659613636683171961356147108089823548596887091110733998363573478218847299357380865 (-31812029809339600359/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_3 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1005621750662469731310478728298756778901818436528312574620756452838167199429107416998630579325826324155916580616110470145044152487716524257384434878630615986683936918290889148822164820093672489000146879658809552655173061041994912452491486116413697 (-1014780362408268768231/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_4 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 714936642038681598650122514515945299153706656364396212411045180945986183405399671607548976754557796918553969574573160431141128466158040504721433925724365391992566205313639205165244721147795698003773815610596341638095909109087302442119776813756673 (-1016345494706986052343/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_5 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 649090494405689872368428832131440061873631932536995802213115547846500541815771583167703597030006620738641615684862105187443546421247291185199261896404206533053883843558724413425321940871191703067341688362559174461815099055249022585156489133138177 (-1020007889193231770469/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_6 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 312572502061257039167714914995153940427063157164715946943921574174915932235528955772889435547829767999179941513791858092520733225550070051887610649816262609026671499138330416375347985819991529730914707499461609739163259815179164688362274216837250 (-2037180966140634667071/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_7 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 945949871831147401022882675606085319080443667395835035808721770541033318155175475230631650014563290541195991691952861989230871042463412208063985500587277158384772833685518135690079560437904911264828861059670231139098776818564822096513765097934977 (-1992435159385105033983/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_8 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1648777034284099853054349984343121280226106814618657799975207347399639042209044592788886040212066333860246010041288349446433840926089213717402482870494657579192299070793711213071544646555228027431088058655707950904798409511850375494714548340097283 (-503629686803160639003/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_9 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1719403444998320441512197386352087989228529041782617712299024104844154367360159577683584325114894757139704144555933606454186399736598222984369790417193578567600547254971178496981474508735055893629675813379647543951792570062386329317251707568357635 (-40109842503790887/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_10 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 1129149296677775357593038917269742910070986631351667713442473831141343683552430295818718975272766400333670380342802434606648164770730757553750771840268491454002067086279002589813212810018262451152415164644199931234752878741463940261212240900616451 (-2041199348242425664251/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_11 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 3315826693478740724189104548596920594348326148230405557843039148551804835838018793248880843337666378986108411707719789132100286351489838067075922306213246330286031641320069574014000114048833144988242009414567721204506921135685193868109711940030594 (-1964657892152378113071/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_0_12 : ReplayLeaf 67 6 := (decodeReplayLeaf 16 3547335648469201038448800612414928464986562673211870999153689701321520027798873308797867512072820322857808663940743882534048478261477025584056549543405444405656942013118269388886317792482163070166989524445195286895768387597184027657702207900229762 (-25535655259133169/6250000000000000:ℚ) true)

private def tree_adv320B1Span3p18_0 : ChartTree 67 6 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p18_0_0)
          (.leaf leaf_adv320B1Span3p18_0_1))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span3p18_0_2)
              (.leaf leaf_adv320B1Span3p18_0_3))
            (.split 2 true
              (.leaf leaf_adv320B1Span3p18_0_4)
              (.leaf leaf_adv320B1Span3p18_0_5)))
          (.leaf leaf_adv320B1Span3p18_0_6)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p18_0_7)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p18_0_8)
            (.split 2 true
              (.leaf leaf_adv320B1Span3p18_0_9)
              (.leaf leaf_adv320B1Span3p18_0_10))))
        (.leaf leaf_adv320B1Span3p18_0_11)))
    (.leaf leaf_adv320B1Span3p18_0_12)

private theorem support_adv320B1Span3p18_0 : ∀ j, ((model_adv320B1Span3p18_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p18_0_0_valid : leaf_adv320B1Span3p18_0_0.Valid model_adv320B1Span3p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p18_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_1_valid : leaf_adv320B1Span3p18_0_1.Valid model_adv320B1Span3p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p18_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_2_valid : leaf_adv320B1Span3p18_0_2.Valid model_adv320B1Span3p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p18_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_3_valid : leaf_adv320B1Span3p18_0_3.Valid model_adv320B1Span3p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p18_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_4_valid : leaf_adv320B1Span3p18_0_4.Valid model_adv320B1Span3p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p18_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_5_valid : leaf_adv320B1Span3p18_0_5.Valid model_adv320B1Span3p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p18_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_6_valid : leaf_adv320B1Span3p18_0_6.Valid model_adv320B1Span3p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p18_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_7_valid : leaf_adv320B1Span3p18_0_7.Valid model_adv320B1Span3p18_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p18_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_8_valid : leaf_adv320B1Span3p18_0_8.Valid model_adv320B1Span3p18_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p18_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_9_valid : leaf_adv320B1Span3p18_0_9.Valid model_adv320B1Span3p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p18_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_10_valid : leaf_adv320B1Span3p18_0_10.Valid model_adv320B1Span3p18_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p18_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_11_valid : leaf_adv320B1Span3p18_0_11.Valid model_adv320B1Span3p18_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_adv320B1Span3p18_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_0_12_valid : leaf_adv320B1Span3p18_0_12.Valid model_adv320B1Span3p18_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p18_0_12 (by decide +kernel)

private theorem valid_adv320B1Span3p18_0 : tree_adv320B1Span3p18_0.Valid model_adv320B1Span3p18_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p18_0_0_valid,leaf_adv320B1Span3p18_0_1_valid⟩,⟨⟨⟨leaf_adv320B1Span3p18_0_2_valid,leaf_adv320B1Span3p18_0_3_valid⟩,⟨leaf_adv320B1Span3p18_0_4_valid,leaf_adv320B1Span3p18_0_5_valid⟩⟩,leaf_adv320B1Span3p18_0_6_valid⟩⟩,⟨⟨leaf_adv320B1Span3p18_0_7_valid,⟨leaf_adv320B1Span3p18_0_8_valid,⟨leaf_adv320B1Span3p18_0_9_valid,leaf_adv320B1Span3p18_0_10_valid⟩⟩⟩,leaf_adv320B1Span3p18_0_11_valid⟩⟩,leaf_adv320B1Span3p18_0_12_valid⟩

theorem middlePrimal_replay_adv320B1Span3p18_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p18_0.orders model_adv320B1Span3p18_0.signs := by
    simpa only [model_adv320B1Span3p18_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p18_0.orders model_adv320B1Span3p18_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p18_0.orders model_adv320B1Span3p18_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p18_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p18_0_0_valid
    · exact cap_adv320B1Span3p18_0_1_valid
    · exact cap_adv320B1Span3p18_0_2_valid
    · exact cap_adv320B1Span3p18_0_3_valid
    · exact cap_adv320B1Span3p18_0_4_valid
    · exact cap_adv320B1Span3p18_0_5_valid
  have hExtra : model_adv320B1Span3p18_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p18_0.extra.bound := by
    simp only [model_adv320B1Span3p18_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p18_0.signs i (model_adv320B1Span3p18_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p18_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p18_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p18_0 valid_adv320B1Span3p18_0
private def cap_adv320B1Span3p18_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_1_2_valid : cap_adv320B1Span3p18_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p18_1 : ChartReplay 128 17 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 41083747321903661417171532854166298073239841442321045647277426841546861602634179320096085338606219445044822508584498285465052693083604134975438727294270573123845376827528558244728896604956773641333607134727856396831190729051511640480769573843623366908942337081437887022053524697121926205784009178697118244919506974915513603353865592171349103732086916369926841081832040911017285265183715648704891134238823141778863958895023035209933158266508 j.val
  caps := ![cap_adv320B1Span3p18_0_0,cap_adv320B1Span3p18_0_1,cap_adv320B1Span3p18_1_2,cap_adv320B1Span3p18_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p18_1_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 2925626678830497208558865625686468836245919492565343868078904381333887061936742748861480809515846912783471361934142146089863615338123373076328525050296164677296985264967525485672682481389128711385280772951017130287136773865596839003813581296619650 (-2001928971619508259/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_1_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 2868699990284873697978314404190904351856518942417501290658119214706046143953439060163920675631168994385909605428196929818367904008143057811111711292370655788435221993125203222262491424004039358393055056634810521112129895309496631310894111035613440 (-1954096973460454800789/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_1_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 2310906543678460986384384963108073164705917158456739472241977299720645308157909070305395041580480926877361987320335903250842590590639877505751452514411731400985066048719891932066937283593290027729789010398150071943756400834197812494078232897093762 (-504714073293873233169/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_1_3 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3264189433428930687629979860670899537171921907812131263704074223316592169433859498704981249354665267253822638664599847780799099357596945595368059945155784157670587302077619176261161531631657865214482883368479679880971872857288273762830298404524162 (-48773713639321434429/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_1_4 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3481278598832838154267392092193526131879570565284931892911953287586140092434572365883945777079780751579403427607580754628938014219926391353015820113611498216488984022912671543068096295162699197850009032313728569212247520765018398400436900083560578 (-100240561124727591639/25000000000000000000:ℚ) true)

private def tree_adv320B1Span3p18_1 : ChartTree 17 4 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p18_1_0)
          (.leaf leaf_adv320B1Span3p18_1_1))
        (.leaf leaf_adv320B1Span3p18_1_2))
      (.leaf leaf_adv320B1Span3p18_1_3))
    (.leaf leaf_adv320B1Span3p18_1_4)

private theorem support_adv320B1Span3p18_1 : ∀ j, ((model_adv320B1Span3p18_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p18_1_0_valid : leaf_adv320B1Span3p18_1_0.Valid model_adv320B1Span3p18_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p18_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_1_1_valid : leaf_adv320B1Span3p18_1_1.Valid model_adv320B1Span3p18_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p18_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_1_2_valid : leaf_adv320B1Span3p18_1_2.Valid model_adv320B1Span3p18_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p18_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_1_3_valid : leaf_adv320B1Span3p18_1_3.Valid model_adv320B1Span3p18_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p18_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_1_4_valid : leaf_adv320B1Span3p18_1_4.Valid model_adv320B1Span3p18_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p18_1_4 (by decide +kernel)

private theorem valid_adv320B1Span3p18_1 : tree_adv320B1Span3p18_1.Valid model_adv320B1Span3p18_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p18_1_0_valid,leaf_adv320B1Span3p18_1_1_valid⟩,leaf_adv320B1Span3p18_1_2_valid⟩,leaf_adv320B1Span3p18_1_3_valid⟩,leaf_adv320B1Span3p18_1_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p18_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p18_1.orders model_adv320B1Span3p18_1.signs := by
    simpa only [model_adv320B1Span3p18_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p18_1.orders model_adv320B1Span3p18_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p18_1.orders model_adv320B1Span3p18_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p18_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p18_0_0_valid
    · exact cap_adv320B1Span3p18_0_1_valid
    · exact cap_adv320B1Span3p18_1_2_valid
    · exact cap_adv320B1Span3p18_0_5_valid
  have hExtra : model_adv320B1Span3p18_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p18_1.extra.bound := by
    simp only [model_adv320B1Span3p18_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p18_1.signs i (model_adv320B1Span3p18_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p18_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p18_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p18_1 valid_adv320B1Span3p18_1
private def cap_adv320B1Span3p18_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1758297070713/2000000000000:ℚ),(7604103/25000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_3_valid : cap_adv320B1Span3p18_2_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_4 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1431815290713/2000000000000:ℚ),(6522733/12500000:ℚ),(5014197/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_4_valid : cap_adv320B1Span3p18_2_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_4) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_7_valid : cap_adv320B1Span3p18_2_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_8_valid : cap_adv320B1Span3p18_2_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_9_valid : cap_adv320B1Span3p18_2_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_9) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_10_valid : cap_adv320B1Span3p18_2_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_11 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_11_valid : cap_adv320B1Span3p18_2_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_11) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_12_valid : cap_adv320B1Span3p18_2_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_12) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_13 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_13_valid : cap_adv320B1Span3p18_2_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_13) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p18_2_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p18_2_14_valid : cap_adv320B1Span3p18_2_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p18_2_14) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p18_2 : ChartReplay 128 128 15 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 20845233126142865607927100440641852315363297785398245872651597801936414158940286305578969017453982567556049005656564038790207733525895186177665781606991607540324574501304675659660889988429893483362444490869497328586764593823383190340282759128688710440894041945743201303065310950112261093779517066688150004042873670296293383024481966951232396084139080893500155662146563234711734526427874405557589973012407465436781872296821354263314642817547158129304670588214973367185398283787789285012109248368657681569606760445567860400042884467249691914370934943704950375140696803040732970699643922868138263010247147429157317589758530899331582786372316466952903459250351017713919600844102360030256646768768604792158689504477569226423873593142436501821835340132595172990857843010577486487279012716142764487471274135344869277677543188983115999488467848763914980289907596503139333334826162676242784990611360978610714290229100314164830490689079415449198162014752515172042353996537184379844303452588766119109724377058344553294511319471467415517331114434297843896281850872538576782124841268377916374894819443573336225148680883592138552156498936529995487064602377266721037656821139041773637445778712630167513048833887065864900663670164859719015671028719045529371629780352103114397633515993426375722160592219620925671350606429655368850307948791417012792289473363083390991988798709927283497143098401312014045695881703154525261182700366186017868080322913998447138460381042861670172143006952145530512241125822853588311899716852495217254461302831327932427742341389822173543620270112972216267261641200789713635717877520699518204317754488198213420352164872189005438647534667250721171043426136756653616686749812151130751652369163041369573099709871824533007005513371517030359174350809885237103940051998147458886518417890843303190573710413474208293882800467571648629740010147598143572340611685753094829393480642830387028050889902281610832895641229793917237353974600641413186447678737296408000774310316887106292282698060792474777082363888995194426234096091031597051743575073894753745427326518620884372080913731141176029390178174835078573097701193160114476312917298235595602778759506532728320780967774659224406811370143008329794903342823733418572391101676324600124878649384739096021170738486601183935211061259290297336500873322151045592227710605579651450346710441449698577727824732152597072668904701767273286624088049337227534491087579599918180602256968692113759379263024390033096956664455958105809104134656526251283179463578753041082918442255394861943636606740479865082010499989076977828204872042636158964604395514576966032553044352649806497397922657435165280317684754140656817616022129650228344616775083934994695621897574835092202266631950930040042375590796365417907403410838953567596675552335616403928617774873121656308235508554137240258614051499076397898541743460536226434289811877613169953838425902248132398751357700835606107475962306922278737726416195433345829024619310625581372279124430419476674823496406573687693391432191007280429420436357320440087142776710636651475166468063869653693343023537837520781401707234812758356982564026693942838780021139080243474068491288084169542361755859637347970637527783647704835594457895558861586325055908595124808066136820291434490772168087402312988990896631629205213408550537105841545142151427795010894101 j.val
  caps := ![cap_adv320B1Span3p18_0_0,cap_adv320B1Span3p18_0_1,cap_adv320B1Span3p18_0_2,cap_adv320B1Span3p18_2_3,cap_adv320B1Span3p18_2_4,cap_adv320B1Span3p18_0_3,cap_adv320B1Span3p18_0_5,cap_adv320B1Span3p18_2_7,cap_adv320B1Span3p18_2_8,cap_adv320B1Span3p18_2_9,cap_adv320B1Span3p18_2_10,cap_adv320B1Span3p18_2_11,cap_adv320B1Span3p18_2_12,cap_adv320B1Span3p18_2_13,cap_adv320B1Span3p18_2_14]
  extra := asRow 0 0

private def leaf_adv320B1Span3p18_2_0 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 343468512513623224300481371682660876218870951747242384271041021572202265922970104299748512153531616587661616807797329357500168128817463306634201354235000700079345031129624812520113183759528614156184907607353087930379686161753998006847026315362560 (-1018862894042037479139/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_1 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1557799557004485673752806618807704736782160105110932583901161732057258423195075891000318118174751554675563904307106094271922381365275109749013054526790680489791757639811217380192155188718928514657109248820442972522651511296552364621033620817883266 (-507759064915217467089/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_2 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 400612979452501512974147134421866156991855524680362268256119726061272888874346587562668734761440046874714239543265129351915992527555134777744357482794243262598364933324530134573719456096292410893187853345775104560230593085831868579156271421665536 (-510456334680033883641/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_3 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 746220256876890665806318552639150906745186148741865678314871631233223630106595099092383403713341472086764622281379102776104352275688206502137321771996239713414862960538668454026981451524265847290363533658736506944138071425058335896939964379611392 (-999348815660974328139/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_4 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 368748205481377187652326417467552993286169847657126269292829273646981107555115182655915991836365251463075354022340103172415414314424562980545773725143485185430941051371928371931946833043013346483071197859819382390442719978910394597099192462471424 (-2028680058551696938293/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_5 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 659321598816482446357262949313056134582649924024395364944704270510197361896332906312327830837139624653168541506997243438242545452594072103450587652492730731006499867891473020839342612054052072167216663451563773069489165313802974924843336387100928 (-203727759290442849879/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_6 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 511937303694627233342148391487341502027952313871256356460236093278847676728225149107447142926459958440968144466108672435680507997258018060085732008582230961689404711192195395167291488559728358480224863771991920310246170637700024692778652112331008 (-407783048538837123/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_7 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 559407367287063919684870886833038991472524999391350520185448627236010338400222202768747293839051646990877777835318466383059646505160482080128685745611448753563755494388602187028904464302622866843484273246841171503698997526151102636278286488969344 (-1011200545976439690231/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_8 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 2278614860502043386621944587998331656129850042088692660865538627593879074516168716641154329477534240877067364610981282325934049660128538666533686809545494959233399491644128774483325351759153984569182544277168740121716515912905076129113870780563718 (-2034320386462935847281/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_9 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 754937774105283031769004289602275506239229355269022390101782345497641463066766159332189541653875239415217830154385157376010400927847778374922012655312028282856255003042649239963709624151584427454188833018523138119608644582714337350676192036573314 (-62687984835800284971/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_10 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1448786429077431302600712274982489893862813206905372708468562611141607478461111254977259260297109741128678071621831501587012998615517511284728363437134409765540542184323151851662884780288133444443705282085869243132984499552660676419879916783501573 (-50629815926389531479/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_11 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1598118591868560502133859450872643211681304291782223489908911747891643597994723809076898462446854355777679026935895461386079346755030200844917254244719621071754220626957211721041462195726857349544622863589114890539323347092324405543875871592775813 (-16337142243069782763/4000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_12 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 2475173756452672197912266224017587897862035481963614598900869141687712775466798362894492024363882951968962587142484388320897693469753825132560236953887072467592425843676100848618658187533173209912888304035166142256545242455040217700449749718831234 (-2042925375550918918533/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_13 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 2423042464255407315835014374427191625375955468068412021526162697956958134674265270082682464327260282919760209103362213530075991678141441938706551534337223280071658289330138307462474886947184699297422751165378833408592689729948935620260055576969733 (-250929189344572227249/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_14 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1819990859469214784467076452436432107814670717494060086497948561653305249678551362029646579186626273499331197966268102698480397736349277788753762210677657944023367687889414514806876198490572328194613818141494906715320900353078826061023893713330306 (-6344132617199095287/1562500000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_15 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 803131030747441548057024989147700869138724644077326119556396427596557615783787069558049619006396270924622392858132335023778963043928875806044604628781064771156660714967694523048084775713233189242922294022345552513734041474181493638059527424983170 (-40592378318901591/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_16 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 265304901266424878330590950806851010890798604932433497823564022912969695610360227887932387853130932877968924024783728312847306976764965256570988587426238440113433300352064319334340018128855681754553625154762812408178366613947066927664887280226560 (-2021050147838159049471/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_17 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1606090177076136846099734411600538099479507166172608323856857391144490880727062305011293493864830030352406495610915767380115133198609294479587276252591727185424365025562731370045502363805727302657557555384693501965281608342419357477611681311645952 (-404700176956001229573/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_18 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 2239961162242580664371674927962253650566843704393330753117628450034054632986542819739128055776929129317645281704192365481019360744969397125933832909528643108525383824763481885594732318123417631173027579021015965754604749118071466853958197616672896 (-50078221826711084283/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_19 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 2495677796646051647081638208414835803517571314253471770929562783555838403361094210901625572523999891890544307600354993162988224453670045581398414727743897654543423618939361597820791165812700510504341139156764578298100700445988176475653183577104514 (-2006845259520664317/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_20 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1625607038570274523718296102134066965945601762701151647487951189251897738720378040606160760338774398342749264543165334004991626554914081642447061802033127650603245459377689164608717304102555182034633653130071833191188040348276248242894648063000832 (-253803265855072294197/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_21 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1591594148121438662460008977886942089799972028976084303264654320166458481506401798673001694897686448288334345177172454754074509093477161619999980810587063858326138189379716406711644079018205214622318041487346567657766461672799607927593081739784320 (-126773459402071866903/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_22 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1496047674421006786901539177828160816360657258710474193188415940111948095103324201609437516182848977037491899145458588606567890934924538242970850366834928133918789965987500312234935298319719765478514681226416808412875450337311417341116802316624002 (-245216989151936772711/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_2_23 : ReplayLeaf 128 15 := (decodeReplayLeaf 16 1457440678309505212721487441476806747371087552390685767195187429140023091880972040697170374956421686173433506893192164955359668585150072609862421845275020220687147142394004580477206585599915786367188892048557882242045302906191255002102651479449728 (-402094977185861711877/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p18_2 : ChartTree 128 15 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p18_2_0)
          (.leaf leaf_adv320B1Span3p18_2_1))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span3p18_2_2)
              (.leaf leaf_adv320B1Span3p18_2_3))
            (.split 2 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p18_2_4)
                (.leaf leaf_adv320B1Span3p18_2_5))
              (.leaf leaf_adv320B1Span3p18_2_6)))
          (.leaf leaf_adv320B1Span3p18_2_7)))
      (.split 1 false
        (.leaf leaf_adv320B1Span3p18_2_8)
        (.split 0 false
          (.leaf leaf_adv320B1Span3p18_2_9)
          (.leaf leaf_adv320B1Span3p18_2_10))))
    (.split 1 false
      (.leaf leaf_adv320B1Span3p18_2_11)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv320B1Span3p18_2_12)
          (.leaf leaf_adv320B1Span3p18_2_13))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv320B1Span3p18_2_14)
                (.split 2 true
                  (.leaf leaf_adv320B1Span3p18_2_15)
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p18_2_16)
                    (.leaf leaf_adv320B1Span3p18_2_17))))
              (.leaf leaf_adv320B1Span3p18_2_18))
            (.leaf leaf_adv320B1Span3p18_2_19))
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p18_2_20)
                (.leaf leaf_adv320B1Span3p18_2_21))
              (.leaf leaf_adv320B1Span3p18_2_22))
            (.leaf leaf_adv320B1Span3p18_2_23)))))

private theorem support_adv320B1Span3p18_2 : ∀ j, ((model_adv320B1Span3p18_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p18_2_0_valid : leaf_adv320B1Span3p18_2_0.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p18_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_1_valid : leaf_adv320B1Span3p18_2_1.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p18_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_2_valid : leaf_adv320B1Span3p18_2_2.Valid model_adv320B1Span3p18_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p18_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_3_valid : leaf_adv320B1Span3p18_2_3.Valid model_adv320B1Span3p18_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p18_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_4_valid : leaf_adv320B1Span3p18_2_4.Valid model_adv320B1Span3p18_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span3p18_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_5_valid : leaf_adv320B1Span3p18_2_5.Valid model_adv320B1Span3p18_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p18_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_6_valid : leaf_adv320B1Span3p18_2_6.Valid model_adv320B1Span3p18_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p18_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_7_valid : leaf_adv320B1Span3p18_2_7.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p18_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_8_valid : leaf_adv320B1Span3p18_2_8.Valid model_adv320B1Span3p18_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p18_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_9_valid : leaf_adv320B1Span3p18_2_9.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p18_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_10_valid : leaf_adv320B1Span3p18_2_10.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p18_2_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_11_valid : leaf_adv320B1Span3p18_2_11.Valid model_adv320B1Span3p18_2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span3p18_2_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_12_valid : leaf_adv320B1Span3p18_2_12.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p18_2_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_13_valid : leaf_adv320B1Span3p18_2_13.Valid model_adv320B1Span3p18_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p18_2_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_14_valid : leaf_adv320B1Span3p18_2_14.Valid model_adv320B1Span3p18_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p18_2_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_15_valid : leaf_adv320B1Span3p18_2_15.Valid model_adv320B1Span3p18_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p18_2_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_16_valid : leaf_adv320B1Span3p18_2_16.Valid model_adv320B1Span3p18_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p18_2_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_17_valid : leaf_adv320B1Span3p18_2_17.Valid model_adv320B1Span3p18_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p18_2_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_18_valid : leaf_adv320B1Span3p18_2_18.Valid model_adv320B1Span3p18_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p18_2_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_19_valid : leaf_adv320B1Span3p18_2_19.Valid model_adv320B1Span3p18_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p18_2_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_20_valid : leaf_adv320B1Span3p18_2_20.Valid model_adv320B1Span3p18_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p18_2_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_21_valid : leaf_adv320B1Span3p18_2_21.Valid model_adv320B1Span3p18_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p18_2_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_22_valid : leaf_adv320B1Span3p18_2_22.Valid model_adv320B1Span3p18_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p18_2_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_2_23_valid : leaf_adv320B1Span3p18_2_23.Valid model_adv320B1Span3p18_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p18_2_23 (by decide +kernel)

private theorem valid_adv320B1Span3p18_2 : tree_adv320B1Span3p18_2.Valid model_adv320B1Span3p18_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p18_2_0_valid,leaf_adv320B1Span3p18_2_1_valid⟩,⟨⟨⟨leaf_adv320B1Span3p18_2_2_valid,leaf_adv320B1Span3p18_2_3_valid⟩,⟨⟨leaf_adv320B1Span3p18_2_4_valid,leaf_adv320B1Span3p18_2_5_valid⟩,leaf_adv320B1Span3p18_2_6_valid⟩⟩,leaf_adv320B1Span3p18_2_7_valid⟩⟩,⟨leaf_adv320B1Span3p18_2_8_valid,⟨leaf_adv320B1Span3p18_2_9_valid,leaf_adv320B1Span3p18_2_10_valid⟩⟩⟩,⟨leaf_adv320B1Span3p18_2_11_valid,⟨⟨leaf_adv320B1Span3p18_2_12_valid,leaf_adv320B1Span3p18_2_13_valid⟩,⟨⟨⟨⟨leaf_adv320B1Span3p18_2_14_valid,⟨leaf_adv320B1Span3p18_2_15_valid,⟨leaf_adv320B1Span3p18_2_16_valid,leaf_adv320B1Span3p18_2_17_valid⟩⟩⟩,leaf_adv320B1Span3p18_2_18_valid⟩,leaf_adv320B1Span3p18_2_19_valid⟩,⟨⟨⟨leaf_adv320B1Span3p18_2_20_valid,leaf_adv320B1Span3p18_2_21_valid⟩,leaf_adv320B1Span3p18_2_22_valid⟩,leaf_adv320B1Span3p18_2_23_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p18_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p18_2.orders model_adv320B1Span3p18_2.signs := by
    simpa only [model_adv320B1Span3p18_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p18_2.orders model_adv320B1Span3p18_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p18_2.orders model_adv320B1Span3p18_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p18_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p18_0_0_valid
    · exact cap_adv320B1Span3p18_0_1_valid
    · exact cap_adv320B1Span3p18_0_2_valid
    · exact cap_adv320B1Span3p18_2_3_valid
    · exact cap_adv320B1Span3p18_2_4_valid
    · exact cap_adv320B1Span3p18_0_3_valid
    · exact cap_adv320B1Span3p18_0_5_valid
    · exact cap_adv320B1Span3p18_2_7_valid
    · exact cap_adv320B1Span3p18_2_8_valid
    · exact cap_adv320B1Span3p18_2_9_valid
    · exact cap_adv320B1Span3p18_2_10_valid
    · exact cap_adv320B1Span3p18_2_11_valid
    · exact cap_adv320B1Span3p18_2_12_valid
    · exact cap_adv320B1Span3p18_2_13_valid
    · exact cap_adv320B1Span3p18_2_14_valid
  have hExtra : model_adv320B1Span3p18_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p18_2.extra.bound := by
    simp only [model_adv320B1Span3p18_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p18_2.signs i (model_adv320B1Span3p18_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p18_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p18_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p18_2 valid_adv320B1Span3p18_2
private def model_adv320B1Span3p18_3 : ChartReplay 128 56 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 922119651374526503418270573643864549112728688824217250826245145281945756796033370259708595434533942352076902323824152369474621775425467881913338163885978916396515781467885823387026886666395548854561446939963885245584444260944739501659792699744307629787120554719598266011271185553043637308032801967742137187449562112067829516705775109426402300355258345094174683895710760444137560889304857307894397345199890481312635478806904413484881557802646803420175905755412006339025363096565866664908169113830989405728620376559805445850702057482060731368222708306804241882035885574010189916457552350730101791148140843793728934663984643754395221301226684044442475691102473639316157332336961222706232800535845317005354999579607647657907442386104106568744401778790804673130902826316936768035332859200716354851540664554352001381527891112218989205932481719130359782588116776310840753745028913882416360708990760011513194628449814429672394414869694555352306188134707286425722525026053783736925183037713224848568917682854154978733896227985065976090800970442201221945979435177307086633973681221668971556128041428712481699688401944390576840862539317535641569951593359985683427772676365634320125111062503627548189832487479806317247060144917999584690302577772829582712159937148977890318674204297314015024887072440702884388791572447932013016082904426216602581485270182936958950039770152526239266289433640534592900162558898311116180860208430603777374488777020617871602776544225 j.val
  caps := ![cap_adv320B1Span3p18_0_0,cap_adv320B1Span3p18_2_7,cap_adv320B1Span3p18_0_1,cap_adv320B1Span3p18_2_10,cap_adv320B1Span3p18_2_12,cap_adv320B1Span3p18_0_5,cap_adv320B1Span3p18_0_2,cap_adv320B1Span3p18_1_2,cap_adv320B1Span3p18_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p18_3_0 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 451145198438581251599881015065037130498868444891362129907457863104975583590582212297853828260531332995328435993587410441159449588397425056731556962272803990166179808051104260602877735838453419501828262960290520188871498781598878282222404454699264 (-2039721421918448138661/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_1 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 645986872297291808297687574510090785595804164019682019503933802857725945719915590974609724985448466200215648939669344084582426405487198302055898645007871950555222096301789627539395117300292972539363814567048065736940635107608740877850546859819138 (-203034843402251970399/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_2 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 399069308064358469657642855059435296044159338372254296129167833043718017902603029629575085937688353393992386053535203246631226322043212484195970880093798048075174715200249814708587899523801802547365653142356679038863248053721193176448317973500160 (-203730684235809770811/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_3 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 558725640952095776090484126577067710131964667354058395190379707928175561087536936616527351988141439907069653774849215400040444496207863794311970340133132539040087837561513466315510462633055176500713461865305514864505260409059900373369034468581632 (-204227310505307230971/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_4 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 498939676561335875762583076115288022462299838819282761206171858794195436791593688264965217841317427249369135432289031809225012733964943143989053511390474442150583223703822842722956926955348403579568102901700358855375430064903979221517948576047234 (-254145191878383264051/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_5 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 774158273614196105414757823324683993903649969344308427918321210846745597664020802576893632541422504333134625890348522542996561636367149799685743389218253299446186600760913135351087581738774962202616376845863528794232060845680462215328147411316865 (-8038888344740007/2000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_6 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 387518275405962852237044888116125637848475434434473305857953136809890839078909548616399612090548306640479913909504085852444202490551781349585427587202132154760274832289153542482752787529859824733667053519321821166282791644416083919177791407587586 (-81436088552180244063/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_7 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3411213160879714630722097219036756755439557872779243343248885129527611107192447842872926291120607164160130036930464306675327667426161909973652768617916616157843917131746160069179659846990923855700856601827633826522256683056470245004593308867977346 (-982230830526682941/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_8 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 1571501545256112808101880198702171691500051665167228785475157446603478832918156053025716642798730614299481894441884017145131913423656129320146182842645035955951052603850155744063128445846335932672408084145078597667155109971841215703579358057652354 (-198242121884133743763/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_9 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2521770961327685970858526264224395954581513594016330688264562155942759168891624049126353844468489088476018327756082879658456385517609411894031603285824022302201868783878008910141361261454393216647973107092229084497650136210557472869085911485038722 (-993940200848724145059/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_10 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3405779797041103902776457007234977028663250018185789226564470954278219854201095074828775028718642270979802534836953455654420622703480579178581096569599047337873584044134414371924764451251847629923871314913265988000522584327076614077396986236268674 (-392266538708714067/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_11 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2559560500544806244988853683972992443624332208234027702889235075573893649961075239804088282970202051755153372929059462671147427656898994989352797584682567076316373937070065653761299966582527849735138452968355960120647788722795237455282925527867522 (-124305823395404287677/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_12 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 1598804042914715628195292035278422599054512606547453796200576204504997871100431746951635728731468296711793603042770830499332582925301553147687808832521138696950123219833294733621966032164406359347537537425661331154072065529858718430182213273149570 (-2031366166554490058529/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_13 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2379716206975966647025674830314899179406819884209396963691435761596005974361004080634415274190405865705530454558309402023511557938052236217325457226102254014852409031089381226443873416097834861546170448839236850071549402788582910652105208036544640 (-993008602989516079953/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p18_3_14 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3272898850061664359786145704429648825333716211044884260035138100265209272797907178375020658888320718853148416587797051959979243595151580083963148355404024175928318622912639736537306229726842549432245686111532297111507911231750585390567357421056130 (-188480876751816897/50000000000000000:ℚ) true)

private def tree_adv320B1Span3p18_3 : ChartTree 56 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p18_3_0)
          (.leaf leaf_adv320B1Span3p18_3_1))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv320B1Span3p18_3_2)
              (.split 1 true
                (.leaf leaf_adv320B1Span3p18_3_3)
                (.leaf leaf_adv320B1Span3p18_3_4)))
            (.leaf leaf_adv320B1Span3p18_3_5))
          (.leaf leaf_adv320B1Span3p18_3_6)))
      (.split 1 false
        (.leaf leaf_adv320B1Span3p18_3_7)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p18_3_8)
            (.leaf leaf_adv320B1Span3p18_3_9))
          (.leaf leaf_adv320B1Span3p18_3_10))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv320B1Span3p18_3_11)
        (.split 0 false
          (.leaf leaf_adv320B1Span3p18_3_12)
          (.leaf leaf_adv320B1Span3p18_3_13)))
      (.leaf leaf_adv320B1Span3p18_3_14))

private theorem support_adv320B1Span3p18_3 : ∀ j, ((model_adv320B1Span3p18_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p18_3_0_valid : leaf_adv320B1Span3p18_3_0.Valid model_adv320B1Span3p18_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p18_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_1_valid : leaf_adv320B1Span3p18_3_1.Valid model_adv320B1Span3p18_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p18_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_2_valid : leaf_adv320B1Span3p18_3_2.Valid model_adv320B1Span3p18_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p18_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_3_valid : leaf_adv320B1Span3p18_3_3.Valid model_adv320B1Span3p18_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span3p18_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_4_valid : leaf_adv320B1Span3p18_3_4.Valid model_adv320B1Span3p18_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span3p18_3_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_5_valid : leaf_adv320B1Span3p18_3_5.Valid model_adv320B1Span3p18_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span3p18_3_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_6_valid : leaf_adv320B1Span3p18_3_6.Valid model_adv320B1Span3p18_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p18_3_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_7_valid : leaf_adv320B1Span3p18_3_7.Valid model_adv320B1Span3p18_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p18_3_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_8_valid : leaf_adv320B1Span3p18_3_8.Valid model_adv320B1Span3p18_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p18_3_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_9_valid : leaf_adv320B1Span3p18_3_9.Valid model_adv320B1Span3p18_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p18_3_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_10_valid : leaf_adv320B1Span3p18_3_10.Valid model_adv320B1Span3p18_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p18_3_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_11_valid : leaf_adv320B1Span3p18_3_11.Valid model_adv320B1Span3p18_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p18_3_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_12_valid : leaf_adv320B1Span3p18_3_12.Valid model_adv320B1Span3p18_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p18_3_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_13_valid : leaf_adv320B1Span3p18_3_13.Valid model_adv320B1Span3p18_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p18_3_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p18_3_14_valid : leaf_adv320B1Span3p18_3_14.Valid model_adv320B1Span3p18_3 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p18_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p18_3_14 (by decide +kernel)

private theorem valid_adv320B1Span3p18_3 : tree_adv320B1Span3p18_3.Valid model_adv320B1Span3p18_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p18_3_0_valid,leaf_adv320B1Span3p18_3_1_valid⟩,⟨⟨⟨leaf_adv320B1Span3p18_3_2_valid,⟨leaf_adv320B1Span3p18_3_3_valid,leaf_adv320B1Span3p18_3_4_valid⟩⟩,leaf_adv320B1Span3p18_3_5_valid⟩,leaf_adv320B1Span3p18_3_6_valid⟩⟩,⟨leaf_adv320B1Span3p18_3_7_valid,⟨⟨leaf_adv320B1Span3p18_3_8_valid,leaf_adv320B1Span3p18_3_9_valid⟩,leaf_adv320B1Span3p18_3_10_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p18_3_11_valid,⟨leaf_adv320B1Span3p18_3_12_valid,leaf_adv320B1Span3p18_3_13_valid⟩⟩,leaf_adv320B1Span3p18_3_14_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p18_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p18_3.orders model_adv320B1Span3p18_3.signs := by
    simpa only [model_adv320B1Span3p18_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p18_3.orders model_adv320B1Span3p18_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p18_3.orders model_adv320B1Span3p18_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p18_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p18_0_0_valid
    · exact cap_adv320B1Span3p18_2_7_valid
    · exact cap_adv320B1Span3p18_0_1_valid
    · exact cap_adv320B1Span3p18_2_10_valid
    · exact cap_adv320B1Span3p18_2_12_valid
    · exact cap_adv320B1Span3p18_0_5_valid
    · exact cap_adv320B1Span3p18_0_2_valid
    · exact cap_adv320B1Span3p18_1_2_valid
    · exact cap_adv320B1Span3p18_0_3_valid
  have hExtra : model_adv320B1Span3p18_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p18_3.extra.bound := by
    simp only [model_adv320B1Span3p18_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p18_3.signs i (model_adv320B1Span3p18_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p18_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p18_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p18_3 valid_adv320B1Span3p18_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p18_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p18_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p18_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p18_3 p ha hb X h

#print axioms solution
