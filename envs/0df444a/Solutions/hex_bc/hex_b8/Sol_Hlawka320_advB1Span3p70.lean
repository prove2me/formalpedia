-- Prove2me | solution 1 for Hlawka320.advB1Span3p70
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:32:48.079821+00:00
-- url     : https://prove2.me/submissions/a46c3d77-43ca-4519-9253-fcfa2f4959c5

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
private def cap_adv320B1Span3p70_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_0_valid : cap_adv320B1Span3p70_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_1_valid : cap_adv320B1Span3p70_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_2_valid : cap_adv320B1Span3p70_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_3_valid : cap_adv320B1Span3p70_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_4_valid : cap_adv320B1Span3p70_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_5_valid : cap_adv320B1Span3p70_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_0_6_valid : cap_adv320B1Span3p70_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p70_0 : ChartReplay 128 62 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 815568684313758983885572594242003830275486241918459223599017012554959826353405364967854404695214821792737092235669934842749120319397492797272298235617199464027331147776924093676853465114819695513637640193843957936691506837312600751250449974222589152418393617060167454605567827555882178887791167770971619703602887694414878236277479946147228126059037099735242731509255438946493119324018667938923855989156358284364671057188410808748925277601313117813030159140190205496996263772301097032219064967407946044115503568393137221006339753497785088939260500119856269583753259498976019112136677552756142104177482093939520436533285563870404685402142360504494225360518575934998166007165989752427890557496420064637807214234606593079798412397751100536764078601423114993711752714759133676718807260478553510240235313609747999136586705279755960830816168491768203314565606374110735690089846219069899044035413161472549408493469011073965186199502168671555592549269879819167893571187147293221775250221915960204540079020044215941278898441568179867600389129199573353882882407460926388481587572761556606343790923791745029325459384056646715290461027072711167488432082447737460819185803537528241997789098906794639265391200852819294427819370994419893327426172612896812850017468506025093425603120562549443512092316715293043937548545579097020417840080220390671979735033971990563828669215181300958631763597535889656096530867599702732827090337465896788294348183660789651016411377913883181232097758212608893352792221130318717078151264369578385828500799157179656494892587045849095788130728039839823064954439104013570940699678058189348968437 j.val
  caps := ![cap_adv320B1Span3p70_0_0,cap_adv320B1Span3p70_0_1,cap_adv320B1Span3p70_0_2,cap_adv320B1Span3p70_0_3,cap_adv320B1Span3p70_0_4,cap_adv320B1Span3p70_0_5,cap_adv320B1Span3p70_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_0_0 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2472916321003965871297950458019583199429948307976749014543936047975703988104425352014952506123222534798623250051141726445280489512019549125880261398276353192449229179933994280660902354755347703740988120259863480886811242322283214147741843303473281 (-990777632491466887653/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_1 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1558308019151924258323049343819002508351917075258288362868179646527718704939108798446755102048554062225659287653705713238908811548572280892675777034817781329963873160289179870148114855998439503684520908933970449586068063939826549575192853940277506 (-403726767466884713421/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_2 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2436655710611827381031344430358785151619472587146605937590510111466711413660263579169816621677742258290778561928275548829124006075837756924377539660725800028645076573578843052095216552475714248831591537764072073738696405123015270412574714499830016 (-5059092065437949439/1250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_3 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2345452562718750664789306561600018220327286358199008343456960599458436255966941732701542200917016502546871434360057376866976408567362649475444817416583171110845599038449140203819557963542962624318359506511937421768844102125160053739539335930818818 (-2003128276499579471739/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_4 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1688156816802668428724551715364221291080677122845711513721701518272327716408275134643848936547232231939201297493653259512298579708574535650700960822115457267942450808030128803000283691915188657633715597312697941490378544821003307126215918313021698 (-2040997379295641399799/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_5 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1337671808679833553542428160465115300822103896881578497503320928137937825308617405048869807517939297949491394768885239526075857762159825859318372108621122120219473114872453599473426880567412980693453331777721705507118451315956249106894918842237058 (-31631136972508753113/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_6 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2275231598538366922147891205201359951802939763308153389802728098064910608397502342059446623556943029143383177430600995044604771199153726544328843469931436814857556542625858815156561375756596280172152357668661110608644178770916481528021737181970562 (-2018033734378870419297/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_7 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2699827523761366415635215666965230510243053878706789781651309746312364442016807504052338402652439296087184484529767916934991786121367245341037090754538680881210068501621299935903952240662557328393470889639204960763545910979142527251632944877486210 (-1996615519381999563813/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_8 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1571585103811974208934992722041057709737120900930890171839251364942990461619719304907570965567110909761621428722507385755592720584166792275024223826968079976015824789212120834516734778376242231489966004239377742364669105228782089733407570506477698 (-203949078266937106833/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_9 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1513284257307619145531740917848570124370371188800886444460140680094454496732646692689759334196902338023167683482178787343677786649436084278591474862753998110769738195978213238221317665874671802203921591948367805157767387451634809712939669399576706 (-1983075105765941402469/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_10 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2857276483402507456153764326298964551316456339219592728482830626507260877278522706478597989888698924859588140641923722444999625792947443928667261284341979010380619652061551371004287461108179746399685979762250060515647963138826346856469810927603841 (-1963421245742925205827/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_11 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2343344818984675691544234768676391299817160059469494033874557911612628500541940294252350583205632924482685296879976465130432104481122598493890130879172955612045909263099838233574104624830284326956549459707401547978689199968258886756026418163056900 (-2012254867258339915443/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_12 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2158586250872665867133820731976610228943421242293687324877154053388601502254377954488169226443312917283790610732011594212668050068546985638704634552251075626114122809727412946135498021933643955679214126534735192892447585901742201332410812252782854 (-3232984028354215653/800000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_13 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2488951358946090475056092111512221564302750051883108311122215268461848612371354364023776515713877264779290498508534252501064589676461623415782740877140205580324444159332934334152381972694887776767143992512569234677957773682584344115436620802838657 (-399081569664115880493/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_14 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1377525671396421023878077231477248261535579156157465086190662060347442566147228191245215326214656578045515923819330266453764783028545004682702581092303271163478058668332357762097338192792391718815016823985815081892377852972233592405192497287946500 (-2040870437775846629199/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_0_15 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3432259550278256487773939475205151926502045902630880509745244812791429517723360662860241834760689572104276465897178582900321975095817811509281948479815995332224754382506546238467972373808245160676140913258620498788432059279702507330372021867794562 (-247072743323873958237/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_0 : ChartTree 62 7 :=
  .split 0 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv320B1Span3p70_0_0)
            (.leaf leaf_adv320B1Span3p70_0_1))
          (.split 0 false
            (.leaf leaf_adv320B1Span3p70_0_2)
            (.split 1 true
              (.leaf leaf_adv320B1Span3p70_0_3)
              (.leaf leaf_adv320B1Span3p70_0_4))))
        (.leaf leaf_adv320B1Span3p70_0_5))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p70_0_6)
        (.split 1 false
          (.leaf leaf_adv320B1Span3p70_0_7)
          (.split 2 true
            (.leaf leaf_adv320B1Span3p70_0_8)
            (.leaf leaf_adv320B1Span3p70_0_9)))))
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p70_0_10)
        (.leaf leaf_adv320B1Span3p70_0_11))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p70_0_12)
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv320B1Span3p70_0_13)
            (.leaf leaf_adv320B1Span3p70_0_14))
          (.leaf leaf_adv320B1Span3p70_0_15))))

private theorem support_adv320B1Span3p70_0 : ∀ j, ((model_adv320B1Span3p70_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_0_0_valid : leaf_adv320B1Span3p70_0_0.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p70_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_1_valid : leaf_adv320B1Span3p70_0_1.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p70_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_2_valid : leaf_adv320B1Span3p70_0_2.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p70_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_3_valid : leaf_adv320B1Span3p70_0_3.Valid model_adv320B1Span3p70_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv320B1Span3p70_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_4_valid : leaf_adv320B1Span3p70_0_4.Valid model_adv320B1Span3p70_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv320B1Span3p70_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_5_valid : leaf_adv320B1Span3p70_0_5.Valid model_adv320B1Span3p70_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p70_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_6_valid : leaf_adv320B1Span3p70_0_6.Valid model_adv320B1Span3p70_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_adv320B1Span3p70_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_7_valid : leaf_adv320B1Span3p70_0_7.Valid model_adv320B1Span3p70_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p70_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_8_valid : leaf_adv320B1Span3p70_0_8.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p70_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_9_valid : leaf_adv320B1Span3p70_0_9.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p70_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_10_valid : leaf_adv320B1Span3p70_0_10.Valid model_adv320B1Span3p70_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p70_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_11_valid : leaf_adv320B1Span3p70_0_11.Valid model_adv320B1Span3p70_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p70_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_12_valid : leaf_adv320B1Span3p70_0_12.Valid model_adv320B1Span3p70_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p70_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_13_valid : leaf_adv320B1Span3p70_0_13.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_adv320B1Span3p70_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_14_valid : leaf_adv320B1Span3p70_0_14.Valid model_adv320B1Span3p70_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p70_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_0_15_valid : leaf_adv320B1Span3p70_0_15.Valid model_adv320B1Span3p70_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv320B1Span3p70_0_15 (by decide +kernel)

private theorem valid_adv320B1Span3p70_0 : tree_adv320B1Span3p70_0.Valid model_adv320B1Span3p70_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p70_0_0_valid,leaf_adv320B1Span3p70_0_1_valid⟩,⟨leaf_adv320B1Span3p70_0_2_valid,⟨leaf_adv320B1Span3p70_0_3_valid,leaf_adv320B1Span3p70_0_4_valid⟩⟩⟩,leaf_adv320B1Span3p70_0_5_valid⟩,⟨leaf_adv320B1Span3p70_0_6_valid,⟨leaf_adv320B1Span3p70_0_7_valid,⟨leaf_adv320B1Span3p70_0_8_valid,leaf_adv320B1Span3p70_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p70_0_10_valid,leaf_adv320B1Span3p70_0_11_valid⟩,⟨leaf_adv320B1Span3p70_0_12_valid,⟨⟨leaf_adv320B1Span3p70_0_13_valid,leaf_adv320B1Span3p70_0_14_valid⟩,leaf_adv320B1Span3p70_0_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p70_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_0.orders model_adv320B1Span3p70_0.signs := by
    simpa only [model_adv320B1Span3p70_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_0.orders model_adv320B1Span3p70_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_0.orders model_adv320B1Span3p70_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p70_0_0_valid
    · exact cap_adv320B1Span3p70_0_1_valid
    · exact cap_adv320B1Span3p70_0_2_valid
    · exact cap_adv320B1Span3p70_0_3_valid
    · exact cap_adv320B1Span3p70_0_4_valid
    · exact cap_adv320B1Span3p70_0_5_valid
    · exact cap_adv320B1Span3p70_0_6_valid
  have hExtra : model_adv320B1Span3p70_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_0.extra.bound := by
    simp only [model_adv320B1Span3p70_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_0.signs i (model_adv320B1Span3p70_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_0 valid_adv320B1Span3p70_0
private def cap_adv320B1Span3p70_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_6_valid : cap_adv320B1Span3p70_1_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_7_valid : cap_adv320B1Span3p70_1_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_7) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_8_valid : cap_adv320B1Span3p70_1_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_9_valid : cap_adv320B1Span3p70_1_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_9) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_10_valid : cap_adv320B1Span3p70_1_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_11 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_11_valid : cap_adv320B1Span3p70_1_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_11) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_12_valid : cap_adv320B1Span3p70_1_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_13 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3864823424833/5000000000000:ℚ),(14375117/50000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_13_valid : cap_adv320B1Span3p70_1_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_13) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_14 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(5028893/20000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_14_valid : cap_adv320B1Span3p70_1_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_14) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_15_valid : cap_adv320B1Span3p70_1_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_15) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p70_1_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p70_1_16_valid : cap_adv320B1Span3p70_1_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p70_1_16) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p70_1 : ChartReplay 128 140 18 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 930925811711318444211481727045823281668642911393269293019560485204546552453187771184586935417973805317315379251963779826574122987402311323998661103126574538982007274411271913202920502585654950471358240230061756406185675744248145185584450534178385252622012457379920418984493265983276390830726572108101314461309900812144766551839087657373548211158588904449824524274277748983665022940680307562632985941155882998115295481086590922654023661441482231314738486173299297852152976730715737207955191352546888206518134061468674379492535662119118771593106191398756485578775428049988837461470105206391452037434940553693449646493176182223535757749444583145839509348486819770730654783049398479824835071112271374530320146409161773092698488314168721299326996569421466498704936459387058591363990711325718100777848751562796156232690681522227343680102965219047383628408617527861864765357632579353843684384202547484598470579434788472771441710120043728747836601369567036017278282640292149003691829626531784236755519752183684005049468441670554206389929586487748203058416008102837884779018845815821856494993683074863386960304878341526962581146168625671957160784650484431467101724820099986930170555661521301643389269032268465836722693391913737848687370322096148937516938154045131663464918761425626905704483427792562568099971874119264037102641445516066629244364234377633998633730996761089233291889657321959415277545099418050160755761792331051950275390517266837391686388874131031546746455241325532986800507595279626568452108168682044737268311838327631204805559262193675779214933720226335530867076973811830768420892679584959618574665674445096766316633426303743109111137644307468257540970991883638929632875033782303465334032608763740411006034200271811349452103564765303020280356449461475362041539167382161740371647717173788245064482622321173191321567568580419565725442426265853986470470161128461425356859570487167266437974213610193432646880419779712427393230000358541084356230042448938177508019290556148868173397821142849681133259715004542378568114201623857547989010006634266993234495414573084663788187658055730609207587663268972375759632831886071221323469178560260932853273341393206864511696855345436904896649364244651146863445374850586896535269838221712001017067735065673720186132242679915185748707196520514154234429218727141235279601109455803620922824704019721402168217301074983267877475276210840724541652477167444059557694351487722789475735578611068564198216556307952015512350570578868816320490193067577909917162002287852580591818353790249708513175313443225912662069588079470791565636867817544220968410909538149959262314594799574141249912857150441014902796755087091954665362593755679623699794263099437020140526837452692647539154967591920891367746273078052080871639223959532172988780874945667831517984219204035480017520296844688119292816548327521282715368480632203448551889017231299800598039036560452558987680081868140275075524807695612368376366950764158159327708481790407165937213630490211087536027121104606046128563815462350590431710887677570642733788097716204956814693404056569955802964414186055156842646924695404738643926129130455555810727170313457610611869622209432763986330389036980228015823886653358873225964008841658998788784062678964790320764158021782949031258779599896074094518105738407995096559097844469007621490561664213152274225582728224199586834334661279755251196953279736085388304108288518082113603356414779815939629642373607269027861268633815979226241178326927775982188697189845877332375840270727763795360717802086594438260002337259164939904719897752679040709074666396256588404972591599614469006862161276948638928200224849549200061953 j.val
  caps := ![cap_adv320B1Span3p70_0_1,cap_adv320B1Span3p70_0_2,cap_adv320B1Span3p70_0_0,cap_adv320B1Span3p70_0_4,cap_adv320B1Span3p70_0_3,cap_adv320B1Span3p70_0_5,cap_adv320B1Span3p70_1_6,cap_adv320B1Span3p70_1_7,cap_adv320B1Span3p70_1_8,cap_adv320B1Span3p70_1_9,cap_adv320B1Span3p70_1_10,cap_adv320B1Span3p70_1_11,cap_adv320B1Span3p70_1_12,cap_adv320B1Span3p70_1_13,cap_adv320B1Span3p70_1_14,cap_adv320B1Span3p70_1_15,cap_adv320B1Span3p70_1_16,cap_adv320B1Span3p70_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_1_0 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2621040322930037494781255727126502556745662115286747259939648679323108962066786313285894642776423636417107731017067329238354869687330952872575328884010454561234145381447400004421495421138213838854747516621475455238250575170781452899704641623683201 (-405337484981064194427/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_1 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1707147999127726454642139141043233545657420988013739353099358101632137714119400728513163526791631625927849342246755063437992988595469944663832745140714771639186388375473355234839307872849177683045440947467331518681236330498111174508771797699850497 (-2020590954605465903061/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_2 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2225102325580711924202812629818439177521896003228218647828596033942644122763697343590123924193760978620888281865507832189248828016484900295269728402108083426811334060133439209282622265420359440010562332101198595509908819503107888880958271488491779 (-1003370412202113231897/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_3 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1954130810923763005253606006660723315820919055605793706951265531322528101730996998202518008750908737011026463247916818214864850754930441119285018455570493043020224909937921608220887135972176591755588705862638497747553621366773064883901041188503812 (-195211960587747171/48828125000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_4 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2668497805854618349048156304135580570015180935478773566043531131563004912235705615680808066353730031035573117537336792616446711348956848986023984567201105402296651965444196780528094633015308073014212119573169859157778955022888715299078218603561095 (-20422312662334975263/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_5 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 3144721666325993761493446237247332685129519865896818653035108033400634962901251809294340060363799692189847119265356167328850471300790422382286093223054749018561194239992489325448045879537150731069952028459818082660369481154474261498624735799152769 (-2018377212936159609129/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_6 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2994551573752420233478901126283547991090890807356245265377306174346484133687120787640410247419295762143186693468468058089480692334197813859377597295562974411105388085438959928130074386766844465971316847798803660490358882020002146894288062393909377 (-1999480124327141100009/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_7 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1855954248327393160187945670231525091259741810481635812807935716966302029955866174044422622593298418049440790248206144954453530543085985034600367478887135599292223538388604799781858311385505409389089723014880262379793277658447864887556586872307969 (-80791624356864082467/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_8 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2063399771810815612965382562295699623866589331095618209183497573410876342128342395165142812354114250290033717216095800495830972471721663295103941717758975476668898827699328678855374115463547870990368107799089215833911202437826084632569047078875393 (-2031371760188351281209/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_9 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1319921866822683918611983985642106366058683126707164714769657745611892946327242654741285724220694401213074438392454430134152211257101467572763673648668010035503018685622502927513816336687999741725816501381240319959864139700886453011413744680833283 (-408567977702132846283/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_10 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2605911561918293860246440692092727196839579679657500792172582443331606230007723702686167406290075730968113741033108468426732630600789403723399368136663889576394169093639488552176384979630530011235705493777665769236060149575265055455033932282179713 (-2470902058030066449/625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_11 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2235951653907772443992846772689422800205369529486056212593997008790366917774757189548449501769303960320107037532152865469608990732022607682943884535403729361354103722879087172497805990922753984998034969327666499142544618240804208056322167201300737 (-202615862428802673/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_12 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1266373543417638393466570077600193519240427804880393040456333080353463461199337155345954501017507433302515421865004210577020088587073572237033757725641496396800043737503178686347955739439071380802309272578634405068848381946421021020038000789270787 (-508599897446661247269/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_13 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2024813873713730492283796797761826893209948021542244435796823394525650300713181750817635676578966881291792178906694394580541714781766970856044858503469900797156271186633860627450757072930108519737240172950321568456200477247407878208696854404276354 (-254965180161515260947/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_14 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1984867179733710389721878599860398385408079160311671061476006854560522523029352129000904146963113968859138152901716109748174076248494145144650433550764612127288853266072626246664692538295915679142879679153075895579522006462644124524503990101217793 (-2030708778414069908061/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_15 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2686270486682860653932636758246880898798646341866836640854765511359858920287791003638296873313609520432535090323305497805547051260532682768467766290126140923785779410895641668476727560937019815560494897454781776237217638483331003937021552019234945 (-407704512834954502623/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_16 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1527105722833478510873787244150618824387891124441786734988399130710727000722740536645928042031108466486783484491347711499781032724037113044454618452328541163619812965962150780580286683330167309683884488196941597983910004082275336614781709697126530 (-126794857508981504403/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_17 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1071166248783168159228745765521631301566272143954712966953313877789240178148604096030059349874455490046113788632871437560966219493490122689242018483342607500191299012810305784502539717381834216802951106124483823774043861393128000634375256700395650 (-508322551548773141811/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_18 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1492593668991706634015597155513584143858069925406295897380355359054695827282955909873416499346817200418112583401981993690658928728926359428521099710414931016642564175083949542246816296409550424321785773377380308094596728017113653713818505687036034 (-505055145610615180281/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_19 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1159443232311329542118791225956211940288754445963993946982378112075353014659782211471229805122096481817113682248953782905386918167527032587482687345589115377620472161268579547478793120274255222157288786877729743578391832050922996660422729029599489 (-1019225863287688274421/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_20 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2114698005001804778747259082423791932825720310468683234020700267522773404895728018403907282417811537806347730874318731758618552466098235449772983368944999833960473843033364540552812379883079799940165571413896619568012715554768514198159157487444097 (-394698283347365604867/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_21 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1653646508105299165458033790485350802060324289052930227944286014918020129383185716945242895933282198434852830068995918594661606722225044419544023457228818655876241422922808941340119180744086577263904824455416083959905252500943250934078229721587971 (-2038677211013552965263/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_22 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2236122808293860351507784722024291047117036620046132690265596228575158624948413021600822099906158056509995829244378841147145856808443835860821398239332754368105654793735212293431796408708270511857661510876687331488832323417835178156798352125071490 (-2014671543671684220309/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_23 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1432203207417515864590129457411068185585024299800482390156832253151180756680047207847396452332579812344644448855515585810610955543108394391421184657404716685127090980518831855540696267669225288319930046498633156480247137087920572004127737402060929 (-251602809313782560523/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_24 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2437252888607541055354679021028396045276935995262071162724247631837954983161443241537330792489695263155221024347238785576555825786650810725479302386408462748184366650609652990273533952656338742235590632197999068097811835108266700442387203745620097 (-249076658587415712063/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_25 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2489369594523234571243264769473016359353528611716018789934712960876257064652699175654263171616206377929835667815088978711566038020557405299594164284423412202710804094631178382289952817396878863270396903507393197597584645939502103238352384690143361 (-40726448832759027/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_26 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1740679359956168821216753034371645738042126152775442978440269032514284530707688302461382685612651151588921110848604443883348663041495416516464616180825997695383686311000737589477878967971439178107007742960921313762763998100895251812014429757706370 (-50758459813893988467/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_27 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 464889096202795625498361594983276369235550769304443207135345460079312943880168485664716399739247420853625359689522251848289488789382265730794832105012195096124205636445102886045036922998300891904201446102853002882351935471892005223102244948082817 (-500694846124653663/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_28 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2586891910297239956273092160813751623336535698604471503939277888074728854119355691347416106678933884554339697879172985296260321796451657851027214545866708515890038759359947422307591674035188362075289226266238182348108477063294353089043215437762690 (-252083639553558076773/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_29 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2443946923924868504032853540641398313275565942045057496925778484370970590226846965222676963305914742699951155004878050064460780672252271807613122181142243682587812465340751195673591539880246701367712023877158018546974322096287848322697535997800578 (-250807789431917325993/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_30 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1577351034870424986143815520473110323196893390972837421209104511413475019110181875034120779765734743805407828668262609781293939308143064606390316530547117848040825428518222937955762500535593642496416376026160073903097085057265324875057686855004417 (-127084454440096292487/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_31 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1040310376652056222575471373134874809611623395062572762852530905162336664103476958778985647424413419533759285698759822123586569646819708344107177144202969992280620531952550408135353463480065629706724024133440822065753300440141534989638238755160321 (-127624765208407568769/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_32 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1041437453419732610758752093293189038183392081498487632598687054347177014901018669015270988839620191005312939218864967150534934289256987524639731250838241702923446163970178692134688033959131827491547644232973731815134331788817292215319312978628737 (-63401565307590785901/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_33 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 2313610762141101999092249274169828217463074749857802922626207150265694976699954205968909688287259136675581314085833157513461737463267978321002928846675884989828448673327176949419042352704866051566323197520089149401108637412827200363137032172765313 (-125680734621286819047/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_34 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1369247904510491426081686757658195068231278558709279196859423833829019392778721199818698172996618929019377156759920745306841461267170815772274753809141177974934152301686728411447346204062622613741283532670578850723742911317585919345249566444527745 (-199955013988388346477/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_35 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 708728928977121497966846705660867697155562194928002628482696198588500845146453267433881062243624779452817756730705555622273965331871972106939819996354751522770003358270070681189507463862704398180009578017863924688191301284367908023772540951797890 (-406874755082971164831/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p70_1_36 : ReplayLeaf 140 18 := (decodeReplayLeaf 16 1839555803598676686094624009703397175961139932440836989895469521475110985383760548276591520407715225187954088136364583845400911640429591588637146461261222031835465044919173575931220762200248514302360166192696794208361707288859668652386177787883649 (-394514635282417635543/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_1 : ChartTree 140 18 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p70_1_0)
        (.split 2 true
          (.split 0 true
            (.leaf leaf_adv320B1Span3p70_1_1)
            (.leaf leaf_adv320B1Span3p70_1_2))
          (.leaf leaf_adv320B1Span3p70_1_3)))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p70_1_4)
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv320B1Span3p70_1_5)
              (.leaf leaf_adv320B1Span3p70_1_6))
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p70_1_7)
                (.leaf leaf_adv320B1Span3p70_1_8))
              (.leaf leaf_adv320B1Span3p70_1_9)))
          (.split 0 false
            (.leaf leaf_adv320B1Span3p70_1_10)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p70_1_11)
              (.leaf leaf_adv320B1Span3p70_1_12))))))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_adv320B1Span3p70_1_13)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p70_1_14)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B1Span3p70_1_15)
              (.split 1 false
                (.leaf leaf_adv320B1Span3p70_1_16)
                (.split 2 true
                  (.leaf leaf_adv320B1Span3p70_1_17)
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p70_1_18)
                    (.leaf leaf_adv320B1Span3p70_1_19)))))
            (.split 0 false
              (.leaf leaf_adv320B1Span3p70_1_20)
              (.leaf leaf_adv320B1Span3p70_1_21)))))
      (.split 1 false
        (.leaf leaf_adv320B1Span3p70_1_22)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p70_1_23)
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv320B1Span3p70_1_24)
                (.leaf leaf_adv320B1Span3p70_1_25))
              (.split 1 false
                (.split 2 false
                  (.split 2 true
                    (.leaf leaf_adv320B1Span3p70_1_26)
                    (.leaf leaf_adv320B1Span3p70_1_27))
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p70_1_28)
                    (.leaf leaf_adv320B1Span3p70_1_29)))
                (.split 2 true
                  (.split 1 true
                    (.leaf leaf_adv320B1Span3p70_1_30)
                    (.leaf leaf_adv320B1Span3p70_1_31))
                  (.leaf leaf_adv320B1Span3p70_1_32))))
            (.split 1 false
              (.leaf leaf_adv320B1Span3p70_1_33)
              (.split 2 true
                (.split 1 true
                  (.leaf leaf_adv320B1Span3p70_1_34)
                  (.leaf leaf_adv320B1Span3p70_1_35))
                (.leaf leaf_adv320B1Span3p70_1_36)))))))

private def supportIndex_adv320B1Span3p70_1 {n : ℕ} (start : ℕ) (h : start+n≤140)
    (j : Fin n) : Fin 140 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span3p70_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span3p70_1.support (supportIndex_adv320B1Span3p70_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p70_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span3p70_1.support (supportIndex_adv320B1Span3p70_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p70_1_through140 : ∀ j : Fin 12, ((model_adv320B1Span3p70_1.support (supportIndex_adv320B1Span3p70_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p70_1 : ∀ j, ((model_adv320B1Span3p70_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span3p70_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span3p70_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span3p70_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span3p70_1_through128 a
    rwa [hEq] at hValid
  by_cases ht140 : j.val<140
  · let a : Fin 12 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span3p70_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span3p70_1_through140 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span3p70_1_0_valid : leaf_adv320B1Span3p70_1_0.Valid model_adv320B1Span3p70_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p70_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_1_valid : leaf_adv320B1Span3p70_1_1.Valid model_adv320B1Span3p70_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false) leaf_adv320B1Span3p70_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_2_valid : leaf_adv320B1Span3p70_1_2.Valid model_adv320B1Span3p70_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p70_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_3_valid : leaf_adv320B1Span3p70_1_3.Valid model_adv320B1Span3p70_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_adv320B1Span3p70_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_4_valid : leaf_adv320B1Span3p70_1_4.Valid model_adv320B1Span3p70_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p70_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_5_valid : leaf_adv320B1Span3p70_1_5.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p70_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_6_valid : leaf_adv320B1Span3p70_1_6.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p70_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_7_valid : leaf_adv320B1Span3p70_1_7.Valid model_adv320B1Span3p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p70_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_8_valid : leaf_adv320B1Span3p70_1_8.Valid model_adv320B1Span3p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p70_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_9_valid : leaf_adv320B1Span3p70_1_9.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p70_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_10_valid : leaf_adv320B1Span3p70_1_10.Valid model_adv320B1Span3p70_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p70_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_11_valid : leaf_adv320B1Span3p70_1_11.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p70_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_12_valid : leaf_adv320B1Span3p70_1_12.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p70_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_13_valid : leaf_adv320B1Span3p70_1_13.Valid model_adv320B1Span3p70_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span3p70_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_14_valid : leaf_adv320B1Span3p70_1_14.Valid model_adv320B1Span3p70_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p70_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_15_valid : leaf_adv320B1Span3p70_1_15.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p70_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_16_valid : leaf_adv320B1Span3p70_1_16.Valid model_adv320B1Span3p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p70_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_17_valid : leaf_adv320B1Span3p70_1_17.Valid model_adv320B1Span3p70_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p70_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_18_valid : leaf_adv320B1Span3p70_1_18.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span3p70_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_19_valid : leaf_adv320B1Span3p70_1_19.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span3p70_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_20_valid : leaf_adv320B1Span3p70_1_20.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p70_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_21_valid : leaf_adv320B1Span3p70_1_21.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p70_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_22_valid : leaf_adv320B1Span3p70_1_22.Valid model_adv320B1Span3p70_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p70_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_23_valid : leaf_adv320B1Span3p70_1_23.Valid model_adv320B1Span3p70_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p70_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_24_valid : leaf_adv320B1Span3p70_1_24.Valid model_adv320B1Span3p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p70_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_25_valid : leaf_adv320B1Span3p70_1_25.Valid model_adv320B1Span3p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p70_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_26_valid : leaf_adv320B1Span3p70_1_26.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p70_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_27_valid : leaf_adv320B1Span3p70_1_27.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p70_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_28_valid : leaf_adv320B1Span3p70_1_28.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span3p70_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_29_valid : leaf_adv320B1Span3p70_1_29.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span3p70_1_29 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_30_valid : leaf_adv320B1Span3p70_1_30.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span3p70_1_30 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_31_valid : leaf_adv320B1Span3p70_1_31.Valid model_adv320B1Span3p70_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p70_1_31 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_32_valid : leaf_adv320B1Span3p70_1_32.Valid model_adv320B1Span3p70_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p70_1_32 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_33_valid : leaf_adv320B1Span3p70_1_33.Valid model_adv320B1Span3p70_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p70_1_33 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_34_valid : leaf_adv320B1Span3p70_1_34.Valid model_adv320B1Span3p70_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span3p70_1_34 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_35_valid : leaf_adv320B1Span3p70_1_35.Valid model_adv320B1Span3p70_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p70_1_35 (by decide +kernel)
private theorem leaf_adv320B1Span3p70_1_36_valid : leaf_adv320B1Span3p70_1_36.Valid model_adv320B1Span3p70_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p70_1_36 (by decide +kernel)

private theorem valid_adv320B1Span3p70_1 : tree_adv320B1Span3p70_1.Valid model_adv320B1Span3p70_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p70_1_0_valid,⟨⟨leaf_adv320B1Span3p70_1_1_valid,leaf_adv320B1Span3p70_1_2_valid⟩,leaf_adv320B1Span3p70_1_3_valid⟩⟩,⟨leaf_adv320B1Span3p70_1_4_valid,⟨⟨⟨leaf_adv320B1Span3p70_1_5_valid,leaf_adv320B1Span3p70_1_6_valid⟩,⟨⟨leaf_adv320B1Span3p70_1_7_valid,leaf_adv320B1Span3p70_1_8_valid⟩,leaf_adv320B1Span3p70_1_9_valid⟩⟩,⟨leaf_adv320B1Span3p70_1_10_valid,⟨leaf_adv320B1Span3p70_1_11_valid,leaf_adv320B1Span3p70_1_12_valid⟩⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p70_1_13_valid,⟨leaf_adv320B1Span3p70_1_14_valid,⟨⟨leaf_adv320B1Span3p70_1_15_valid,⟨leaf_adv320B1Span3p70_1_16_valid,⟨leaf_adv320B1Span3p70_1_17_valid,⟨leaf_adv320B1Span3p70_1_18_valid,leaf_adv320B1Span3p70_1_19_valid⟩⟩⟩⟩,⟨leaf_adv320B1Span3p70_1_20_valid,leaf_adv320B1Span3p70_1_21_valid⟩⟩⟩⟩,⟨leaf_adv320B1Span3p70_1_22_valid,⟨leaf_adv320B1Span3p70_1_23_valid,⟨⟨⟨leaf_adv320B1Span3p70_1_24_valid,leaf_adv320B1Span3p70_1_25_valid⟩,⟨⟨⟨leaf_adv320B1Span3p70_1_26_valid,leaf_adv320B1Span3p70_1_27_valid⟩,⟨leaf_adv320B1Span3p70_1_28_valid,leaf_adv320B1Span3p70_1_29_valid⟩⟩,⟨⟨leaf_adv320B1Span3p70_1_30_valid,leaf_adv320B1Span3p70_1_31_valid⟩,leaf_adv320B1Span3p70_1_32_valid⟩⟩⟩,⟨leaf_adv320B1Span3p70_1_33_valid,⟨⟨leaf_adv320B1Span3p70_1_34_valid,leaf_adv320B1Span3p70_1_35_valid⟩,leaf_adv320B1Span3p70_1_36_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p70_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_1.orders model_adv320B1Span3p70_1.signs := by
    simpa only [model_adv320B1Span3p70_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_1.orders model_adv320B1Span3p70_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_1.orders model_adv320B1Span3p70_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p70_0_1_valid
    · exact cap_adv320B1Span3p70_0_2_valid
    · exact cap_adv320B1Span3p70_0_0_valid
    · exact cap_adv320B1Span3p70_0_4_valid
    · exact cap_adv320B1Span3p70_0_3_valid
    · exact cap_adv320B1Span3p70_0_5_valid
    · exact cap_adv320B1Span3p70_1_6_valid
    · exact cap_adv320B1Span3p70_1_7_valid
    · exact cap_adv320B1Span3p70_1_8_valid
    · exact cap_adv320B1Span3p70_1_9_valid
    · exact cap_adv320B1Span3p70_1_10_valid
    · exact cap_adv320B1Span3p70_1_11_valid
    · exact cap_adv320B1Span3p70_1_12_valid
    · exact cap_adv320B1Span3p70_1_13_valid
    · exact cap_adv320B1Span3p70_1_14_valid
    · exact cap_adv320B1Span3p70_1_15_valid
    · exact cap_adv320B1Span3p70_1_16_valid
    · exact cap_adv320B1Span3p70_0_6_valid
  have hExtra : model_adv320B1Span3p70_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_1.extra.bound := by
    simp only [model_adv320B1Span3p70_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_1.signs i (model_adv320B1Span3p70_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_1 valid_adv320B1Span3p70_1

private def model_adv320B1Span3p70_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3307817021972372564219090761474201651691086998648796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 727717749402184169288317722490413210365627402558425042767402819466757920299711566251463993402344187467104191761889958175052313142610996259717462910597382201639920834586266277667610705038314892111729982892722560738430582900805099554 (-47184293801929056819/12500000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_2 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_2_0

private theorem support_adv320B1Span3p70_2 : ∀ j, ((model_adv320B1Span3p70_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_2_0_valid : leaf_adv320B1Span3p70_2_0.Valid model_adv320B1Span3p70_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_2_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_2 : tree_adv320B1Span3p70_2.Valid model_adv320B1Span3p70_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_2_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_2.orders model_adv320B1Span3p70_2.signs := by
    simpa only [model_adv320B1Span3p70_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_2.orders model_adv320B1Span3p70_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_2.orders model_adv320B1Span3p70_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_2.extra.bound := by
    simp only [model_adv320B1Span3p70_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_2.signs i (model_adv320B1Span3p70_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_2 valid_adv320B1Span3p70_2

private def model_adv320B1Span3p70_3 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3307817021972372564219090761474201651691086998648796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 727717749402184169288317722490413210365627402558425042767402819466757920299711566251463993402344187467104191761889958175052312332513955656117245357123925809964398453957829064574644071655316521236020134986402544108544598496448184354 (-377474350317993627/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_3 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_3_0

private theorem support_adv320B1Span3p70_3 : ∀ j, ((model_adv320B1Span3p70_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_3_0_valid : leaf_adv320B1Span3p70_3_0.Valid model_adv320B1Span3p70_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_3 : tree_adv320B1Span3p70_3.Valid model_adv320B1Span3p70_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_3.orders model_adv320B1Span3p70_3.signs := by
    simpa only [model_adv320B1Span3p70_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_3.orders model_adv320B1Span3p70_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_3.orders model_adv320B1Span3p70_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_3.extra.bound := by
    simp only [model_adv320B1Span3p70_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_3.signs i (model_adv320B1Span3p70_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_3 valid_adv320B1Span3p70_3

private def model_adv320B1Span3p70_4 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2782652401561943770587740875165902312517915216846148 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 726133158209258230767914776721058771926843282470384900750600379757246526567687056510277682450747471453128074994155120968152521798951166315321156964539168868017522341973277045177271142227793379866221736852103779476111853245744668706 (-941631018156154203/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_4 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_4_0

private theorem support_adv320B1Span3p70_4 : ∀ j, ((model_adv320B1Span3p70_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_4_0_valid : leaf_adv320B1Span3p70_4_0.Valid model_adv320B1Span3p70_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_4 : tree_adv320B1Span3p70_4.Valid model_adv320B1Span3p70_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_4.orders model_adv320B1Span3p70_4.signs := by
    simpa only [model_adv320B1Span3p70_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_4.orders model_adv320B1Span3p70_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_4.orders model_adv320B1Span3p70_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_4.extra.bound := by
    simp only [model_adv320B1Span3p70_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_4.signs i (model_adv320B1Span3p70_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_4 valid_adv320B1Span3p70_4

private def model_adv320B1Span3p70_5 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2604094236767535341205772311413319647253659248884712 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_5_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 723836504141568630489446330131724272514399342381215715331034155036474311206258362204365164458274408374821156691799388164620215943471990325692713191944407160829362837114536837608032032917380409294660389570554878281868857065230426146 (-1877305556406379262349/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_5 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_5_0

private theorem support_adv320B1Span3p70_5 : ∀ j, ((model_adv320B1Span3p70_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_5_0_valid : leaf_adv320B1Span3p70_5_0.Valid model_adv320B1Span3p70_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_5_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_5 : tree_adv320B1Span3p70_5.Valid model_adv320B1Span3p70_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_5_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_5.orders model_adv320B1Span3p70_5.signs := by
    simpa only [model_adv320B1Span3p70_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_5.orders model_adv320B1Span3p70_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_5.orders model_adv320B1Span3p70_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_5.extra.bound := by
    simp only [model_adv320B1Span3p70_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_5.signs i (model_adv320B1Span3p70_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_5 valid_adv320B1Span3p70_5

private def model_adv320B1Span3p70_6 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1990114806548773046569759725716520738366987290936945793203728700876970587039468570995049966036992185004 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_6_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2561077499875218031846271628737815262181819925834399143438109951446832327102702552792989764366405789481227236928798126621274185946836530278131013021062971638154686432005085835176707216816577756603290274474055007248925316916532161696998580752158720 (-406162599504104541747/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_6 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p70_6_0

private theorem support_adv320B1Span3p70_6 : ∀ j, ((model_adv320B1Span3p70_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_6_0_valid : leaf_adv320B1Span3p70_6_0.Valid model_adv320B1Span3p70_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_6_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_6 : tree_adv320B1Span3p70_6.Valid model_adv320B1Span3p70_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_6_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_6.orders model_adv320B1Span3p70_6.signs := by
    simpa only [model_adv320B1Span3p70_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_6.orders model_adv320B1Span3p70_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_6.orders model_adv320B1Span3p70_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_6.extra.bound := by
    simp only [model_adv320B1Span3p70_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_6.signs i (model_adv320B1Span3p70_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_6 valid_adv320B1Span3p70_6

private def model_adv320B1Span3p70_7 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3563556440944858167137502133464008256275915971224528 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 745024402929669588783094015262761798625178317247948773984043088106720193015877497236224052057822337879345099437882413944924806117787630326644353073370694219680785960779685329627327274879179595670334342482861733199891145021586202667 (-772902949564539/200000000000000:ℚ) true)

private def tree_adv320B1Span3p70_7 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_7_0

private theorem support_adv320B1Span3p70_7 : ∀ j, ((model_adv320B1Span3p70_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_7_0_valid : leaf_adv320B1Span3p70_7_0.Valid model_adv320B1Span3p70_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_7_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_7 : tree_adv320B1Span3p70_7.Valid model_adv320B1Span3p70_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_7_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_7.orders model_adv320B1Span3p70_7.signs := by
    simpa only [model_adv320B1Span3p70_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_7.orders model_adv320B1Span3p70_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_7.orders model_adv320B1Span3p70_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_7.extra.bound := by
    simp only [model_adv320B1Span3p70_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_7.signs i (model_adv320B1Span3p70_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_7 valid_adv320B1Span3p70_7

private def model_adv320B1Span3p70_8 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 905564522556740835801359816764899188795961087050125 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3260621160111673288457143117425976420281098534962892244286076104400597722793313453381606997081299340228232399693657409383068786638726234950399140755147680539854325475216442429097032866799455536523750842400740423691881161267880332882556211414876194 (-117358639971986698947/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_8 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_8_0

private theorem support_adv320B1Span3p70_8 : ∀ j, ((model_adv320B1Span3p70_8.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_8_0_valid : leaf_adv320B1Span3p70_8_0.Valid model_adv320B1Span3p70_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_8_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_8 : tree_adv320B1Span3p70_8.Valid model_adv320B1Span3p70_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_8_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_8 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_8.orders model_adv320B1Span3p70_8.signs := by
    simpa only [model_adv320B1Span3p70_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_8.orders model_adv320B1Span3p70_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_8.orders model_adv320B1Span3p70_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_8.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_8.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_8.extra.bound := by
    simp only [model_adv320B1Span3p70_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_8.signs i (model_adv320B1Span3p70_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_8 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_8 valid_adv320B1Span3p70_8

private def model_adv320B1Span3p70_9 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 905564522556740835801359816764899188795961087050125 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3267700403497155909395290795969250529101815455638476651634419191945008436267380845174140081822773162794714983251606048639985748078784244844589214518885750889524087487963634340113020545984385650257744226177933710639656573475218741234390855374053410 (-1881815027715931109403/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_9 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_9_0

private theorem support_adv320B1Span3p70_9 : ∀ j, ((model_adv320B1Span3p70_9.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_9_0_valid : leaf_adv320B1Span3p70_9_0.Valid model_adv320B1Span3p70_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_9_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_9 : tree_adv320B1Span3p70_9.Valid model_adv320B1Span3p70_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_9_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_9 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_9.orders model_adv320B1Span3p70_9.signs := by
    simpa only [model_adv320B1Span3p70_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_9.orders model_adv320B1Span3p70_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_9.orders model_adv320B1Span3p70_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_9.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_9.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_9.extra.bound := by
    simp only [model_adv320B1Span3p70_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_9.signs i (model_adv320B1Span3p70_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_9 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_9 valid_adv320B1Span3p70_9

private def model_adv320B1Span3p70_10 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 22127080534263310534931848111743617492868871256956275566917713112783906123100081613918245479870264424611 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_10_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3387956142368153736083212740471746873313044523024797785016009974553511113954944863271100765868240082158406577152661168173808167010590249596410010802042275788945783002708842455473706532706710416716898862869590176189125680336296332585957181557469238 (-1951068361726182878313/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_10 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p70_10_0

private theorem support_adv320B1Span3p70_10 : ∀ j, ((model_adv320B1Span3p70_10.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_10_0_valid : leaf_adv320B1Span3p70_10_0.Valid model_adv320B1Span3p70_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_10_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_10 : tree_adv320B1Span3p70_10.Valid model_adv320B1Span3p70_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_10_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_10 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_10.orders model_adv320B1Span3p70_10.signs := by
    simpa only [model_adv320B1Span3p70_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_10.orders model_adv320B1Span3p70_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_10.orders model_adv320B1Span3p70_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_10.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_10.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_10.extra.bound := by
    simp only [model_adv320B1Span3p70_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_10.signs i (model_adv320B1Span3p70_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_10 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_10 valid_adv320B1Span3p70_10

private def model_adv320B1Span3p70_11 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p70_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3243336494589736929056468174926950461334746892671040282052521864089104386203112969393498815952227883354772936894341897467618299538619933717804798362110325080029399160088427412566406153153889341194446960496210461546682330370128418243523892951425058 (-1015642696290114980721/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p70_11 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p70_11_0

private theorem support_adv320B1Span3p70_11 : ∀ j, ((model_adv320B1Span3p70_11.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p70_11_0_valid : leaf_adv320B1Span3p70_11_0.Valid model_adv320B1Span3p70_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p70_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p70_11_0 (by decide +kernel)

private theorem valid_adv320B1Span3p70_11 : tree_adv320B1Span3p70_11.Valid model_adv320B1Span3p70_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p70_11_0_valid

theorem middlePrimal_replay_adv320B1Span3p70_11 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p70_11.orders model_adv320B1Span3p70_11.signs := by
    simpa only [model_adv320B1Span3p70_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p70_11.orders model_adv320B1Span3p70_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p70_11.orders model_adv320B1Span3p70_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p70_11.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p70_11.extra.eval (chartPoint p X)≤model_adv320B1Span3p70_11.extra.bound := by
    simp only [model_adv320B1Span3p70_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p70_11.signs i (model_adv320B1Span3p70_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p70_11 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p70_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p70_11 valid_adv320B1Span3p70_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 12) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 12 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 12 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p70_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_7 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_8 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_9 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_10 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p70_11 p ha hb X h

#print axioms solution
