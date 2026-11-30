-- Prove2me | solution 1 for Hlawka350.advB2Span11p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:38.717129+00:00
-- url     : https://prove2.me/submissions/73fa9ffa-4e17-4295-8d9d-7dd9294ce416

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_0_valid : cap_adv350B2Span11_2_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_1_valid : cap_adv350B2Span11_2_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_2_valid : cap_adv350B2Span11_2_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_3_valid : cap_adv350B2Span11_2_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_4_valid : cap_adv350B2Span11_2_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_5_valid : cap_adv350B2Span11_2_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_6_valid : cap_adv350B2Span11_2_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_2_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_2_7_valid : cap_adv350B2Span11_2_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_2_7) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_2 : ChartReplay 64 89 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 538755429677395318483656202964434534930920503848234191671491261221418270788315663590145003025580942648432117321474818004241783137964914235725790301567472895689225648404728687212351760759931124265789542935140481097769418867423961477794636096500086951489510017024916168001510334671709953336058658939159584676562505346607093780590348948442113871160201247712901800817868099329285329095869419144513831607927914302006662722911430085090126561476660639988219904416057392505841725561337716195666637285728359408315030988630889704806115447230986464263752432097392036367641945151519750579284110108687140204817256142997525549108299046154298940515362366328140807410466355813240339413342465409975267526990874270721744867964501774785724730781649488120839740221714401562821072335710529971940930069934535901128415174495691628020796586346495910679545592258934426487484501940533347325344018355271914090689860237295085496283489697934768030003143314499321139541545812418473946919210381530308456066306750163725429070866634093138088128021338047698944347545137105112854653821777350246341794936507921763118568820931040926909444050764658647089393423671390026271882512745393989820437022082683617819358355829979531489916487041936231171413129569223614368220008893955047049793855896472247194809617036959697981605161444782759740083630282186372657815422856449850818870644630469325497003187627476232280041302886142441562736465935825204622204016109354010015757779724998365765373446985189386021414932057089578055036594316749866469317044151694516424377847621410926499188162445606752167532843509397051688877456850517299311993976498071267085598938772745835206952455739236855615387979306258304060681001569647065227301710910383729417679777134965794109765551575588521582210183377014424200951281509555036348353228655991040740892516922277701009419983950560860722906376545898456699354821285520391134623505170143715957246697809865462037950865631826713542860735638972565059861319552354578150825625507324161093449716495248726458245548599587981679712835005364316904056715564020722029789019812825509922558748833815135160512062613685714547865645868606982454210314302566079101814080588908694564331494069803723911546525430977457804359996643822586782009903931859642964856960743770145504196183166260717898792858085612804944193929712211911564714745865725986551 j.val
  caps := ![cap_adv350B2Span11_2_0,cap_adv350B2Span11_2_1,cap_adv350B2Span11_2_2,cap_adv350B2Span11_2_3,cap_adv350B2Span11_2_4,cap_adv350B2Span11_2_5,cap_adv350B2Span11_2_6,cap_adv350B2Span11_2_7]
  extra := asRow 0 0

private def leaf_adv350B2Span11_2_0 : ReplayLeaf 89 8 := (decodeReplayLeaf 15 86380991903696616832887224756588885991272398171708606211751793278190572912940411861964512490437247517865805361481709563864766173791550362347937270871217871443274694096166825620911943972413468814029753655397146568479990886907564162 (-37788841039381228659/7812500000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_1 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 390036570872424799980690668588423271404045313564558974770437037180595938764456534208269466004141594618840480669229530538696157817691793267878934208706734381139572173453925599688816541971445573175930336743713712933751546129871289528316158539034753 (-593272345852810613673/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_2 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1328020508961524281455613781410076302595133895715820226153260035351774973220502664475424223490632526865132837363556536044142129451020764957695560971408465753848394265033751357211689302082655116424821174966731376969219953692099024862579336691646594 (-300379980698242927317/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_3 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2031653198814286284895574913706400250044371277062416518541293169469707696222795202746965161108747416304061500100520529607729367236154610172721879172091002972120479545251527184577705559064658772279291179424708346303413711776817623933698257594036353 (-584854097675033090349/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_4 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 505455941572005320721534367867450300860882558548182231902165363592282082976550460697749577591843415998067694791808108824050704548679294112415773095103766399573526141406964202101547131022264539080151155988591718557929428573895613495910061819027712 (-2417009317868131138593/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_5 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 393374771644816620107681223452226407914135071465712578764681904849083913158181237132635263572160864046628807128957581291262600306294600801901103207650058921550143394787292099868955694494366400200937917697989136025515622783813235223202781920911489 (-2372011387767360700527/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_6 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1636004817294958045936528754450953164794830558006547331456148468199972595993453855184918052521734069367335138729954400406493443948846118540508941140096466908219596931716234846216139343291153878123873854749747453918174046100871053734081186392641665 (-243188892571297451403/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_7 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1542084557708207685601412847875054481719772367715360485374224157623421451539823804991207266484916554253547395541981785804390320684172571888177236410515951970117127346696912327088543803013764058368544213064349220468239494718960091236692292041310470 (-119792961086596302741/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_8 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 661826870817254691127430723586066539376590505184373359718609051372285383615930247369085238942237176496401142424963780587683656404260769533073904061907706574094088551251948436838694472411973209554685681748663336699233049083573404449800722457690374 (-23517092753343243/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_9 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1073126645026434985842694581429294482113091958955273662629850154608628537111772768708708670512962141312353469712445109149786123185215079651931022865622259474953070492669775951108602821325612028492188611791132666380444561837104699830340607288393990 (-119861848088196023229/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_10 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 847911201689495564875347274980050751760253128043535926166389952828464191746940765081104955529818099528719413525133649563600723724266813123443830915755767452552777597911242494078418231793650972611786479826422478050564209422872857889855231502889222 (-1201861734012363804951/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_11 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1151506628132594391940587606861345573684196537047903208629190816119613153886745153308989779790840142910833655572576993140416101371813302699899587252982419598475717456643522268495672161937743775937942753341161900915864657497061705218481585301328135 (-2432488794338766717861/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_12 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1419932445951272258902752448464514194352441010482794077527146152334708035019289350792287019861603161776168814047931343981629412549548574693607388517884749353195399154348087252100226225463114378815315628993353751253226516791182505333992362234896647 (-298823930725393967673/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_13 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1865395609778792200445149534755370158616336431674195205271485155424569849831407759236512206043254224113124817578584145212734682980258100267673115299750180724030593759339181876802180165252844059282094941325022888107913156283206919756125764177764614 (-1214583361023413827263/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_14 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 765651528154518437136312767006624361784455838366749981628855931958558901154037221773120971821947836980879904976829819441761858364399029629287043698295254332139257031208264737830728220164024843240292956390361365118928079327658729521777527015928070 (-597689447353282384911/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_15 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 711778712078360100470283534514105899854973680246352416177099336274408271988191351712546061874398462082772800816483518761366228564525058384242154143078045647953243761827036370669611412060510023881393785050149255847313256948320864329047520121295111 (-2420350529421588556443/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_16 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 523908395215362819822222813834135813955628920285436058312058028704497354759388964109304572789571932058662960120992534383253779009794402325228557799738185156208868660647220893360529803581546921798359748040031790404877906695692868706906394420257031 (-2402753518964350792683/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_17 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 517242230114611019809273272179911039765545880834141937253475042873110951889399127080235561359759666177008561287840715868590334662229595110118763242108319509220114276358436054334436187100761335171462521231239003053789777231522927215007290587496577 (-76035523413734988273/15625000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_18 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 592747178982149037153849448864063812517438711270830611933387018111838562319256059398576679997071971096872359683344286790674280525251918617433684624673331542533134688945924164689469220975606980881852707225102784049815267906236600159845627247481095 (-59881792433171390439/12500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_2_19 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 425032993450110159558866231756466445807088689250999154238701827306455885218345998176481943357459838212378877691510066009518449975297312030879581302217682479839977136878267496457505562351605472663022644220541677430901530171200694466241229932527879 (-2366596619768277099057/500000000000000000000:ℚ) true)

private def tree_adv350B2Span11_2 : ChartTree 89 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B2Span11_2_0)
          (.leaf leaf_adv350B2Span11_2_1))
        (.split 0 true
          (.leaf leaf_adv350B2Span11_2_2)
          (.leaf leaf_adv350B2Span11_2_3)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B2Span11_2_4)
          (.leaf leaf_adv350B2Span11_2_5))
        (.leaf leaf_adv350B2Span11_2_6)))
    (.split 2 false
      (.split 0 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_adv350B2Span11_2_7)
            (.leaf leaf_adv350B2Span11_2_8))
          (.split 1 true
            (.leaf leaf_adv350B2Span11_2_9)
            (.leaf leaf_adv350B2Span11_2_10)))
        (.split 2 true
          (.leaf leaf_adv350B2Span11_2_11)
          (.leaf leaf_adv350B2Span11_2_12)))
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.leaf leaf_adv350B2Span11_2_13)
            (.leaf leaf_adv350B2Span11_2_14))
          (.split 2 true
            (.leaf leaf_adv350B2Span11_2_15)
            (.leaf leaf_adv350B2Span11_2_16)))
        (.split 0 true
          (.leaf leaf_adv350B2Span11_2_17)
          (.split 2 true
            (.leaf leaf_adv350B2Span11_2_18)
            (.leaf leaf_adv350B2Span11_2_19)))))

private theorem support_adv350B2Span11_2 : ∀ j, ((model_adv350B2Span11_2.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_2_0_valid : leaf_adv350B2Span11_2_0.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_adv350B2Span11_2_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_1_valid : leaf_adv350B2Span11_2_1.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_2_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_2_valid : leaf_adv350B2Span11_2_2.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_adv350B2Span11_2_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_3_valid : leaf_adv350B2Span11_2_3.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_adv350B2Span11_2_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_4_valid : leaf_adv350B2Span11_2_4.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_adv350B2Span11_2_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_5_valid : leaf_adv350B2Span11_2_5.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_2_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_6_valid : leaf_adv350B2Span11_2_6.Valid model_adv350B2Span11_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_adv350B2Span11_2_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_7_valid : leaf_adv350B2Span11_2_7.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350B2Span11_2_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_8_valid : leaf_adv350B2Span11_2_8.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350B2Span11_2_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_9_valid : leaf_adv350B2Span11_2_9.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_2_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_10_valid : leaf_adv350B2Span11_2_10.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv350B2Span11_2_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_11_valid : leaf_adv350B2Span11_2_11.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_adv350B2Span11_2_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_12_valid : leaf_adv350B2Span11_2_12.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv350B2Span11_2_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_13_valid : leaf_adv350B2Span11_2_13.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_adv350B2Span11_2_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_14_valid : leaf_adv350B2Span11_2_14.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv350B2Span11_2_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_15_valid : leaf_adv350B2Span11_2_15.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) leaf_adv350B2Span11_2_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_16_valid : leaf_adv350B2Span11_2_16.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv350B2Span11_2_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_17_valid : leaf_adv350B2Span11_2_17.Valid model_adv350B2Span11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false) leaf_adv350B2Span11_2_17 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_18_valid : leaf_adv350B2Span11_2_18.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false) leaf_adv350B2Span11_2_18 (by decide +kernel)
private theorem leaf_adv350B2Span11_2_19_valid : leaf_adv350B2Span11_2_19.Valid model_adv350B2Span11_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true) leaf_adv350B2Span11_2_19 (by decide +kernel)

private theorem valid_adv350B2Span11_2 : tree_adv350B2Span11_2.Valid model_adv350B2Span11_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_2_0_valid,leaf_adv350B2Span11_2_1_valid⟩,⟨leaf_adv350B2Span11_2_2_valid,leaf_adv350B2Span11_2_3_valid⟩⟩,⟨⟨leaf_adv350B2Span11_2_4_valid,leaf_adv350B2Span11_2_5_valid⟩,leaf_adv350B2Span11_2_6_valid⟩⟩,⟨⟨⟨⟨leaf_adv350B2Span11_2_7_valid,leaf_adv350B2Span11_2_8_valid⟩,⟨leaf_adv350B2Span11_2_9_valid,leaf_adv350B2Span11_2_10_valid⟩⟩,⟨leaf_adv350B2Span11_2_11_valid,leaf_adv350B2Span11_2_12_valid⟩⟩,⟨⟨⟨leaf_adv350B2Span11_2_13_valid,leaf_adv350B2Span11_2_14_valid⟩,⟨leaf_adv350B2Span11_2_15_valid,leaf_adv350B2Span11_2_16_valid⟩⟩,⟨leaf_adv350B2Span11_2_17_valid,⟨leaf_adv350B2Span11_2_18_valid,leaf_adv350B2Span11_2_19_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_2 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_2.orders model_adv350B2Span11_2.signs := by
    simpa only [model_adv350B2Span11_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_2.orders model_adv350B2Span11_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_2.orders model_adv350B2Span11_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_2.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_2_0_valid
    · exact cap_adv350B2Span11_2_1_valid
    · exact cap_adv350B2Span11_2_2_valid
    · exact cap_adv350B2Span11_2_3_valid
    · exact cap_adv350B2Span11_2_4_valid
    · exact cap_adv350B2Span11_2_5_valid
    · exact cap_adv350B2Span11_2_6_valid
    · exact cap_adv350B2Span11_2_7_valid
  have hExtra : model_adv350B2Span11_2.extra.eval (chartPoint p X)≤model_adv350B2Span11_2.extra.bound := by
    simp only [model_adv350B2Span11_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_2.signs i (model_adv350B2Span11_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_2 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_2 valid_adv350B2Span11_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_2 p ha hb X h

#print axioms solution
