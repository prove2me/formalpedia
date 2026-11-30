-- Prove2me | solution 1 for Hlawka320.advB1Span3p29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:29:40.192858+00:00
-- url     : https://prove2.me/submissions/071e9396-1847-4a62-900b-54fd40a55b06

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
private def cap_adv320B1Span3p29_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p29_0_0_valid : cap_adv320B1Span3p29_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p29_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p29_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p29_0_1_valid : cap_adv320B1Span3p29_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p29_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p29_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p29_0_2_valid : cap_adv320B1Span3p29_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p29_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p29_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p29_0_3_valid : cap_adv320B1Span3p29_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p29_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p29_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p29_0_4_valid : cap_adv320B1Span3p29_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p29_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p29_0 : ChartReplay 128 68 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 70072107719974025995017676795672245881665212892272623453867875841347533390968115942482220730629146789775572296972869106553895320889685699712082581211793768439611983837086223204237587187039368637555694332831842711607285069674845815586719619779373538660058634908430457251971020627732518968171904383768962135542842292679259272243664161082281877710544254792922030796373819702314518038517100234171390299777435012571468152695449974336838659357396911741934195468887307477019668236227506901303977444940477505179239781568314152928097397982851044519443000516685268471980026140872231999560114472153478438310471871750858292894331715934925813719592853672266094139548511383995426700423356372467150402681405090052336352968368177354209463096937852507825588560947640136671929463284453510076278302537687942184324846262459541892941304691200566374873130966444254559964258195852502984518437422818454733345054935266823919144669374695454845280145713936951942671841104006722793880186869241294343625559983926063283069867832482431730642181638511664044008270857190572441378523566034357072185594971601043558791578730163423274737440666136893323286571858574456846066089916932489588087478053985741394258126414206407678004537532394506661185516378816336824752258084685901280671702529881355191104140031653165235265223557195519560350796917266115875584838979376442539555069697425779410476090931102030915817498447001114999093240945054031826862122245423132126933386090865416777855498535078854377463081754107042967361852347659049117145488965565818834578072867324982044513751843922818876915520934631728681648752819704018840539266418979266857860985531056540386638800085567818452906740926922893722210909229425571777355470252639930112291819496010622100487602698882111628764734804518501681751689716101180 j.val
  caps := ![cap_adv320B1Span3p29_0_0,cap_adv320B1Span3p29_0_1,cap_adv320B1Span3p29_0_2,cap_adv320B1Span3p29_0_3,cap_adv320B1Span3p29_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p29_0_0 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 418700828150423586903049391172329795991828750218450538348426815674401023729643086447107721863345208845268207452460037743105622417798462827024186278782515213487959407500734358998653830366905964645547405342806668751966618473147545981815781681496320 (-2022098673921145371009/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_1 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 865649109864348509440892669167756961108998949772986319408446185404213669611931179473713087686620899022608029135103643034208495536867170327031349545320820218653068785286795086777460771045187621715779848524352768471858662021267626759665588392808578 (-2039747436531606953769/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_2 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 1175703081318181292431987911112236031967944784658262382627039236639798946383183361576501230532740748300441564253295919937237564293722035747335537443143654072930349419929667610230665605154386985491419778340829514389697347190945906780075473743630594 (-2035814558536031350677/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_3 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 592794558350326494135257392680812584152158340627353809441010539331816707686807056064594003431892596724751988281557719313735627069817288248918038863405029031364968385035555711741764410957227614637420493291280488154576159245412786784588561224302722 (-2025592522137312041433/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_4 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 871229743052972677564324829805085816599648226965049168637349348772253249585971518303245687132836749402082701511684917550959551717428136527855581394877797795282733458597655095865653048260721112181471208088927972489588451817958284223546313660223618 (-102107612675293969017/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_5 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 2555153802553408711035352371191993562229067365560160636262342404187423485214447079939695463022756204531578322227417892995231708335051903949334454176698154692837482814168385951496243650050350608793086510086650990367241968869622054050420021132402818 (-126306941374582533999/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_6 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3371672825076129494294987203945901143704720205287475585138619496835792054539050190017924964441325187449377082103177220894428589847711460024083255561369598031480117824014716877282564932553804333008789994245551632439029478781012975738589492805443714 (-1941691070290976253/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_7 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 2703111989714325040583968568787176919862199657209781301490861479589642635989039353285555239663640645642099749922189144695734379796064323295068506099702294358368459684815091111663104788035325672354802106241559945352781213581707137158916220380106882 (-25173256813776189/6250000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_8 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 551117176014865985109123540366884597330659442051619211775989446351367242440397189885436089131131026206660812922897078765512419060782757429719246821724561389410560746227322056869107719286785625642580521563710789530031410508941026142759444415664258 (-398959841637294810639/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_9 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3436527834876309362091148381035748899249212845629782242656644697728020417735602807487278425088842358848627492291079122543319570696272974842321652214225933032686229200954705974315766516428989828789767785539201562964685194792733804056930449837228162 (-395807999163788847/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_10 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3266154622307571631952124488324183960726522373710452493241636401650627909487579892302530136053753037453159217916950665636407528777243673067714115984264079773009132851551991611421061685184082782000004362071988537810549874137200294638860831115792514 (-958267444913192861739/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_11 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3163001819518282910832250858377720366814895012594086171057550778118184655686111649763511086153173967183363130736189238096862621196637426022414596169975198462726599487332805840327364286869356918257525181569433566894658321087485711025219679509414016 (-248430710745758979/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_12 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3071448288304302818323473124010303548300082069425213603281315710782956530829908765405973100137394350790727870554084837005067918445182948485060619702540737736509820316449910692702435526455196406622882781380615312804361967424418578038647801045512322 (-1978212299428661553/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_13 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3071515880091230346522658475242438301077611897986658690448045176920126311888461123031175019716217848940190642046881010192827321240487929432180944761278065166236547434206881748647291128499063753432521727725833260912096802569642947564496272984236292 (-250712138043289346037/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p29_0_14 : ReplayLeaf 68 5 := (decodeReplayLeaf 16 3260051878379466131005136068553865022665309169595392495187641587879970942587524674756851221303431131080060538960086601331500289183913746612518690143847444379589940365038016649316340196243119508427160222985643945129858056739972064481097868620406918 (-234676302038693323329/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p29_0 : ChartTree 68 5 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv320B1Span3p29_0_0)
            (.leaf leaf_adv320B1Span3p29_0_1))
          (.split 2 false
            (.leaf leaf_adv320B1Span3p29_0_2)
            (.split 0 false
              (.leaf leaf_adv320B1Span3p29_0_3)
              (.leaf leaf_adv320B1Span3p29_0_4))))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p29_0_5)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p29_0_6)
            (.leaf leaf_adv320B1Span3p29_0_7))))
      (.split 1 false
        (.split 0 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p29_0_8)
            (.leaf leaf_adv320B1Span3p29_0_9))
          (.leaf leaf_adv320B1Span3p29_0_10))
        (.leaf leaf_adv320B1Span3p29_0_11)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B1Span3p29_0_12)
        (.leaf leaf_adv320B1Span3p29_0_13))
      (.leaf leaf_adv320B1Span3p29_0_14))

private theorem support_adv320B1Span3p29_0 : ∀ j, ((model_adv320B1Span3p29_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p29_0_0_valid : leaf_adv320B1Span3p29_0_0.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p29_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_1_valid : leaf_adv320B1Span3p29_0_1.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p29_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_2_valid : leaf_adv320B1Span3p29_0_2.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p29_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_3_valid : leaf_adv320B1Span3p29_0_3.Valid model_adv320B1Span3p29_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_adv320B1Span3p29_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_4_valid : leaf_adv320B1Span3p29_0_4.Valid model_adv320B1Span3p29_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_adv320B1Span3p29_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_5_valid : leaf_adv320B1Span3p29_0_5.Valid model_adv320B1Span3p29_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p29_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_6_valid : leaf_adv320B1Span3p29_0_6.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p29_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_7_valid : leaf_adv320B1Span3p29_0_7.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_adv320B1Span3p29_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_8_valid : leaf_adv320B1Span3p29_0_8.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p29_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_9_valid : leaf_adv320B1Span3p29_0_9.Valid model_adv320B1Span3p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p29_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_10_valid : leaf_adv320B1Span3p29_0_10.Valid model_adv320B1Span3p29_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p29_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_11_valid : leaf_adv320B1Span3p29_0_11.Valid model_adv320B1Span3p29_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_adv320B1Span3p29_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_12_valid : leaf_adv320B1Span3p29_0_12.Valid model_adv320B1Span3p29_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p29_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_13_valid : leaf_adv320B1Span3p29_0_13.Valid model_adv320B1Span3p29_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p29_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p29_0_14_valid : leaf_adv320B1Span3p29_0_14.Valid model_adv320B1Span3p29_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p29_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p29_0_14 (by decide +kernel)

private theorem valid_adv320B1Span3p29_0 : tree_adv320B1Span3p29_0.Valid model_adv320B1Span3p29_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p29_0_0_valid,leaf_adv320B1Span3p29_0_1_valid⟩,⟨leaf_adv320B1Span3p29_0_2_valid,⟨leaf_adv320B1Span3p29_0_3_valid,leaf_adv320B1Span3p29_0_4_valid⟩⟩⟩,⟨leaf_adv320B1Span3p29_0_5_valid,⟨leaf_adv320B1Span3p29_0_6_valid,leaf_adv320B1Span3p29_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p29_0_8_valid,leaf_adv320B1Span3p29_0_9_valid⟩,leaf_adv320B1Span3p29_0_10_valid⟩,leaf_adv320B1Span3p29_0_11_valid⟩⟩,⟨⟨leaf_adv320B1Span3p29_0_12_valid,leaf_adv320B1Span3p29_0_13_valid⟩,leaf_adv320B1Span3p29_0_14_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p29_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p29_0.orders model_adv320B1Span3p29_0.signs := by
    simpa only [model_adv320B1Span3p29_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p29_0.orders model_adv320B1Span3p29_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p29_0.orders model_adv320B1Span3p29_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p29_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p29_0_0_valid
    · exact cap_adv320B1Span3p29_0_1_valid
    · exact cap_adv320B1Span3p29_0_2_valid
    · exact cap_adv320B1Span3p29_0_3_valid
    · exact cap_adv320B1Span3p29_0_4_valid
  have hExtra : model_adv320B1Span3p29_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p29_0.extra.bound := by
    simp only [model_adv320B1Span3p29_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p29_0.signs i (model_adv320B1Span3p29_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p29_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p29_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p29_0 valid_adv320B1Span3p29_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p29_0 p ha hb X h

#print axioms solution
