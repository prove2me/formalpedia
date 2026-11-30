-- Prove2me | solution 1 for Hlawka330.advB0Span2p119
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:38:27.091649+00:00
-- url     : https://prove2.me/submissions/7b6bda52-cad2-4bf1-a3fe-5b67af35a8af

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p119_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_0_0_valid : cap_adv330B0Span2p119_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_0_1_valid : cap_adv330B0Span2p119_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_0_2_valid : cap_adv330B0Span2p119_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_0_3_valid : cap_adv330B0Span2p119_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_0_4_valid : cap_adv330B0Span2p119_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_0_5_valid : cap_adv330B0Span2p119_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p119_0 : ChartReplay 64 36 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 50360475592430687468743914751481928050166107780561210963399933479519851329624021954106767087875538839006803825802425342669934298598446904238427584127891041604508507342816419670873739408714825391201296328042134349161517107699124034635120746800144407660049546459490252151871561287656058328341487514263074644171296339011409206241946010824397572974698883723501235279476774422610697251534151599452090716635916653925679466652158293710359216852910477300787598787699050739141209745932757580507100207703941078854210115998551843636619882009096342256379100332417392213998329477299903812401165537332011285010302972461255410898788084212615908744871356384607811830810026698944742134977051163715667626774561152604515338863517701975566281109552512443278048225972568480617317204026366883725832824539033387885402878026279485799379794677863236037070974780364309068606146160358320745576922554795498167003309223709715786327520844502509225460640845768956 j.val
  caps := ![cap_adv330B0Span2p119_0_0,cap_adv330B0Span2p119_0_1,cap_adv330B0Span2p119_0_2,cap_adv330B0Span2p119_0_3,cap_adv330B0Span2p119_0_4,cap_adv330B0Span2p119_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_0_0 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3641152710113829603994691095633790992152492490268530941289525844179275330196759672761238324190884397005618674913583294188696979543865685292469043419779862989776311664316673311158248531911496179185246431057079625658299197490807988767053147713732864 (-419376022459879509/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_1 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3543249692390797227229871355560715279619407037670507726390159993591550510753886264088741729003945511156519159273982928386401740855121588524196190343042144696606688132822174644594227274935866333178575070385067035464434646078638884369469413568462977 (-2040499344912915489/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_2 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3640740413237040249575467240530004812517867651673665049361932795586962014161067788772119482442143409312839976381868777802124564186159828994932436356985168997292323155364532054929354106184995072353929135658287338294721659730719953936275484899188995 (-524160661386826353147/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_3 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3621073703746683418459178153323522538781504634315325304399250564658407706947777933020928588318935161745242552531917978809403711827674265375027952097166220765141456625965603449040308600728103773603759622653163430903168811049758428175837638445662724 (-521329240876039250223/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_4 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3518351534873874358375257676785462590700226565661346766645487044573996732409000536457168057423565930075618823633530020706432905654685666089689364218344932891177428370061870038451858753054301335510991209853496526184079864707097577551974809037419013 (-65538037946659616841/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_5 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3185965784004906197282845074634395597306039808307076159275664766164815142932409890488022250502775625677879147997426592917685777891241225632784385876139874333713103991377979765753001217108239638850729836690765639801259489289328631142036425847664778 (-1026584570020852858053/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_6 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3230390179911262015003040551733442220323317019543524705289207036194687662629227529306821111781548948125846186421401651530462376230430292940941111898699209714219600098073775735820187190581809421626215964307367766826028784002004681184732714364305544 (-2053367301037398330063/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_0_7 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2949660547070420204736536440419358898931554905700098904707810317393025723268757685084053689786769283921054131570595614136903295316197257302914516017918007617747977663136518134802604511996718242143754544969620022735321831461653973194822960848782085 (-2068775928591987501/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_0 : ChartTree 36 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p119_0_0)
          (.leaf leaf_adv330B0Span2p119_0_1))
        (.leaf leaf_adv330B0Span2p119_0_2))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p119_0_3)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p119_0_4)
          (.leaf leaf_adv330B0Span2p119_0_5))))
    (.split 2 true
      (.leaf leaf_adv330B0Span2p119_0_6)
      (.leaf leaf_adv330B0Span2p119_0_7))

private theorem support_adv330B0Span2p119_0 : ∀ j, ((model_adv330B0Span2p119_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_0_0_valid : leaf_adv330B0Span2p119_0_0.Valid model_adv330B0Span2p119_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p119_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_1_valid : leaf_adv330B0Span2p119_0_1.Valid model_adv330B0Span2p119_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p119_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_2_valid : leaf_adv330B0Span2p119_0_2.Valid model_adv330B0Span2p119_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p119_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_3_valid : leaf_adv330B0Span2p119_0_3.Valid model_adv330B0Span2p119_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p119_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_4_valid : leaf_adv330B0Span2p119_0_4.Valid model_adv330B0Span2p119_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p119_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_5_valid : leaf_adv330B0Span2p119_0_5.Valid model_adv330B0Span2p119_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p119_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_6_valid : leaf_adv330B0Span2p119_0_6.Valid model_adv330B0Span2p119_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p119_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_0_7_valid : leaf_adv330B0Span2p119_0_7.Valid model_adv330B0Span2p119_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p119_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p119_0 : tree_adv330B0Span2p119_0.Valid model_adv330B0Span2p119_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p119_0_0_valid,leaf_adv330B0Span2p119_0_1_valid⟩,leaf_adv330B0Span2p119_0_2_valid⟩,⟨leaf_adv330B0Span2p119_0_3_valid,⟨leaf_adv330B0Span2p119_0_4_valid,leaf_adv330B0Span2p119_0_5_valid⟩⟩⟩,⟨leaf_adv330B0Span2p119_0_6_valid,leaf_adv330B0Span2p119_0_7_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p119_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_0.orders model_adv330B0Span2p119_0.signs := by
    simpa only [model_adv330B0Span2p119_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_0.orders model_adv330B0Span2p119_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_0.orders model_adv330B0Span2p119_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p119_0_0_valid
    · exact cap_adv330B0Span2p119_0_1_valid
    · exact cap_adv330B0Span2p119_0_2_valid
    · exact cap_adv330B0Span2p119_0_3_valid
    · exact cap_adv330B0Span2p119_0_4_valid
    · exact cap_adv330B0Span2p119_0_5_valid
  have hExtra : model_adv330B0Span2p119_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_0.extra.bound := by
    simp only [model_adv330B0Span2p119_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_0.signs i (model_adv330B0Span2p119_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_0 valid_adv330B0Span2p119_0
private def cap_adv330B0Span2p119_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_1_0_valid : cap_adv330B0Span2p119_1_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_1_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_1_3_valid : cap_adv330B0Span2p119_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p119_1 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 9819875725496512611634266813247241881901120078863942186597792521266458845270749499770851325858232651980389915351423167966772123421093085303296612283620948054901728985224091873297041190664288715937914095288635910892353084761753345034537226295320695693755924883298902395223627898683713074964752052350270289043970550366394857109076572445530886437792208842970584557157845854762413769694971468074661492401790481418616926039913629576883615684968 j.val
  caps := ![cap_adv330B0Span2p119_1_0,cap_adv330B0Span2p119_0_0,cap_adv330B0Span2p119_0_4,cap_adv330B0Span2p119_1_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_1_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3641804013632947917045218200670116350829182604912092604360876692862294111393937456261674171441103904963488266129654234803358622164141216760679502619983069753717207734750399361148491162879384258017212734005035959379410491531155966759600479275221248 (-2097255202826930133/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_1_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3545895201070110578526608391845846885475229877246255023963718924483777037053207963672290414140972416717143433546153183335020002836074552233724413711100012923645248995641366516173597822743817427989848587529828535947697401675935758414444665833713794 (-2042022858600719739/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_1_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3364243432792126660749021808586162680551644671722488304967768427979092191947317881160185842575561472839126169869473747898387339512766130224265880745534424502540751277190361740019620102174297540643219092713711211342837584121811436069404694674559232 (-1937412579312984322629/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_1 : ChartTree 17 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv330B0Span2p119_1_0)
      (.leaf leaf_adv330B0Span2p119_1_1))
    (.leaf leaf_adv330B0Span2p119_1_2)

private theorem support_adv330B0Span2p119_1 : ∀ j, ((model_adv330B0Span2p119_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_1_0_valid : leaf_adv330B0Span2p119_1_0.Valid model_adv330B0Span2p119_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p119_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_1_1_valid : leaf_adv330B0Span2p119_1_1.Valid model_adv330B0Span2p119_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p119_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_1_2_valid : leaf_adv330B0Span2p119_1_2.Valid model_adv330B0Span2p119_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p119_1_2 (by decide +kernel)

private theorem valid_adv330B0Span2p119_1 : tree_adv330B0Span2p119_1.Valid model_adv330B0Span2p119_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p119_1_0_valid,leaf_adv330B0Span2p119_1_1_valid⟩,leaf_adv330B0Span2p119_1_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p119_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_1.orders model_adv330B0Span2p119_1.signs := by
    simpa only [model_adv330B0Span2p119_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_1.orders model_adv330B0Span2p119_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_1.orders model_adv330B0Span2p119_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p119_1_0_valid
    · exact cap_adv330B0Span2p119_0_0_valid
    · exact cap_adv330B0Span2p119_0_4_valid
    · exact cap_adv330B0Span2p119_1_3_valid
  have hExtra : model_adv330B0Span2p119_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_1.extra.bound := by
    simp only [model_adv330B0Span2p119_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_1.signs i (model_adv330B0Span2p119_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_1 valid_adv330B0Span2p119_1
private def cap_adv330B0Span2p119_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_2_1_valid : cap_adv330B0Span2p119_2_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_2_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_2_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_2_2_valid : cap_adv330B0Span2p119_2_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_2_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_2_3_valid : cap_adv330B0Span2p119_2_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_2_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_2_5_valid : cap_adv330B0Span2p119_2_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_2_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p119_2 : ChartReplay 64 35 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 757805083478833171919017201878795408795909918839284551925164650516096498682560792464803660596330929837426040296349362382692578041782911664365540328442093816549620845364464955514728044352537790234644523792992242751237311566211301181690566823239195024970786853301325525781916236158398339121935474799924469503156694609064411865884890076530541126240465118262936305104826381721707436062516589168594640665966261161337095348027017207193983146769162483465050502646312625169496822585229696859724465399343988528403160988507678792081439366866362792003324629039840387926465713984131527073692860424587221567653677624451786110391270706016066076952886272788704361236780797961358150372599762337938673941866746707033788542856102882377680462762905431070887245208207895466981845013421363053880870289863169661397753232491274621754771256057069524435019766217601360848911816393105719495071842997185267033041059273903640208095116 j.val
  caps := ![cap_adv330B0Span2p119_0_0,cap_adv330B0Span2p119_2_1,cap_adv330B0Span2p119_2_2,cap_adv330B0Span2p119_2_3,cap_adv330B0Span2p119_0_4,cap_adv330B0Span2p119_2_5,cap_adv330B0Span2p119_1_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_2_0 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3639958197840814377709720570582597619757162372633787523939693107984458495413308619598927510602533043651685636434519579782408042364926660239303766572043293672684489852381308685122557404869008749207241462816443638138992020178279473844689884293451906 (-1048096083501517075197/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_1 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3603324569344405972993720387510262255254448841697040271021610478355974202488035784843121002391575154291322517519791309693295133775746849826475548460971216689498497205671150727226281887251507836744695606706462871445430630169429800209497659430224002 (-20750954911345300047/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_2 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3577679255600893090686107969537205566157938140455700354347567806347409609278327631774235750808600803948344559836513274693962544625846257855879029358019172570131016750938897785308190988671683614821192719451781674959648516159669060270868482977079424 (-32192605787073/7812500000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_3 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3250609657379332197602415673493985601407975490300970470094722486896858441665635913643301490425660617589946572159236152026371829148329626742291160693598407539340160401977449191982080034090787710905799961194999060033882945068964027561792741149712512 (-374394553364602101/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_4 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3289646662280960225696117403040036505339128325860829297155322190394208056458858515393688240379731810609014739581888481138008989895920962818507072615651699548785190500872257424665509522080042012947008290951601584827958963273645966480545141646553216 (-947226776236439439/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_5 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3154709049599879325602641046733135956225483008961021343695699121815047731981785153096736005193352292391637522495657282681531387459306315909070144446271204662136246451102071985887717874196416135782847900120760620290977408467773868304862639248384130 (-72669808315068159/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_6 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3051028588074726596896352898522567253843019675764608234897125146484395450526479117043265631505253157321703578158681658017236673168932825873242990852262240914201071478286572338819184431602575258120397675968922665561182820883352723775491213560668290 (-1757037313207884738513/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_7 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3534395637148119068505297077924741394215314829674839684161635350442289115944726646816666464225660831061435365434477883928440552102969894895107992942706401388378533039237712482498780803462701287211260969025146169636854607683015083584539897238003842 (-127212526737204093/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_2_8 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3553024402469977251263027793232136277464863711522773294381849923851545677771694012319058794171806120542002274555462391492060008155038845928134120966249007093841411664767489941541497160916093491962147294612760192719550510040748593468320431558553730 (-204612847028717817/50000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_2 : ChartTree 35 7 :=
  .split 2 true
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.split 2 false
                  (.leaf leaf_adv330B0Span2p119_2_0)
                  (.leaf leaf_adv330B0Span2p119_2_1))
                (.leaf leaf_adv330B0Span2p119_2_2))
              (.leaf leaf_adv330B0Span2p119_2_3))
            (.leaf leaf_adv330B0Span2p119_2_4))
          (.leaf leaf_adv330B0Span2p119_2_5))
        (.leaf leaf_adv330B0Span2p119_2_6))
      (.leaf leaf_adv330B0Span2p119_2_7))
    (.leaf leaf_adv330B0Span2p119_2_8)

private theorem support_adv330B0Span2p119_2 : ∀ j, ((model_adv330B0Span2p119_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_2_0_valid : leaf_adv330B0Span2p119_2_0.Valid model_adv330B0Span2p119_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p119_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_1_valid : leaf_adv330B0Span2p119_2_1.Valid model_adv330B0Span2p119_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p119_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_2_valid : leaf_adv330B0Span2p119_2_2.Valid model_adv330B0Span2p119_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p119_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_3_valid : leaf_adv330B0Span2p119_2_3.Valid model_adv330B0Span2p119_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p119_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_4_valid : leaf_adv330B0Span2p119_2_4.Valid model_adv330B0Span2p119_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p119_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_5_valid : leaf_adv330B0Span2p119_2_5.Valid model_adv330B0Span2p119_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p119_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_6_valid : leaf_adv330B0Span2p119_2_6.Valid model_adv330B0Span2p119_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p119_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_7_valid : leaf_adv330B0Span2p119_2_7.Valid model_adv330B0Span2p119_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p119_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_2_8_valid : leaf_adv330B0Span2p119_2_8.Valid model_adv330B0Span2p119_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p119_2_8 (by decide +kernel)

private theorem valid_adv330B0Span2p119_2 : tree_adv330B0Span2p119_2.Valid model_adv330B0Span2p119_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p119_2_0_valid,leaf_adv330B0Span2p119_2_1_valid⟩,leaf_adv330B0Span2p119_2_2_valid⟩,leaf_adv330B0Span2p119_2_3_valid⟩,leaf_adv330B0Span2p119_2_4_valid⟩,leaf_adv330B0Span2p119_2_5_valid⟩,leaf_adv330B0Span2p119_2_6_valid⟩,leaf_adv330B0Span2p119_2_7_valid⟩,leaf_adv330B0Span2p119_2_8_valid⟩

theorem middlePrimal_replay_adv330B0Span2p119_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_2.orders model_adv330B0Span2p119_2.signs := by
    simpa only [model_adv330B0Span2p119_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_2.orders model_adv330B0Span2p119_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_2.orders model_adv330B0Span2p119_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p119_0_0_valid
    · exact cap_adv330B0Span2p119_2_1_valid
    · exact cap_adv330B0Span2p119_2_2_valid
    · exact cap_adv330B0Span2p119_2_3_valid
    · exact cap_adv330B0Span2p119_0_4_valid
    · exact cap_adv330B0Span2p119_2_5_valid
    · exact cap_adv330B0Span2p119_1_3_valid
  have hExtra : model_adv330B0Span2p119_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_2.extra.bound := by
    simp only [model_adv330B0Span2p119_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_2.signs i (model_adv330B0Span2p119_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_2 valid_adv330B0Span2p119_2

private def model_adv330B0Span2p119_3 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 44596248881034727423731221594553202110028401308101132508952035074588923136051621670293737229344004923525526585196003774422456547479222084997625423339937346 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3991558196955166277458530547947929939157402027159457440730058779376239899860415160155714764688480416384579084956832720416805711727893119260839699421980234836279000242598549029657715957602249452761159853759507947226023931682022168078331549700272129 (-524205669141851347/125000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_3 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p119_3_0

private theorem support_adv330B0Span2p119_3 : ∀ j, ((model_adv330B0Span2p119_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_3_0_valid : leaf_adv330B0Span2p119_3_0.Valid model_adv330B0Span2p119_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p119_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p119_3 : tree_adv330B0Span2p119_3.Valid model_adv330B0Span2p119_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p119_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p119_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_3.orders model_adv330B0Span2p119_3.signs := by
    simpa only [model_adv330B0Span2p119_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_3.orders model_adv330B0Span2p119_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_3.orders model_adv330B0Span2p119_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p119_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_3.extra.bound := by
    simp only [model_adv330B0Span2p119_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_3.signs i (model_adv330B0Span2p119_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_3 valid_adv330B0Span2p119_3

private def model_adv330B0Span2p119_4 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 117025944071476662969903316239573210561831970333640056700547686732423499463146986098092717331709750130308983155755587381205348733012153669025281473757719945 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_4_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3633015857126657590853899843377872175139504774560888523403074500722418697033771713264720771613674544107493019505983653587951568343685339804995904732087106231182191359128608856981457521099811468820155636124776173848411028667109018471482325006811170 (-2092194239289400044921/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_4 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p119_4_0

private theorem support_adv330B0Span2p119_4 : ∀ j, ((model_adv330B0Span2p119_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_4_0_valid : leaf_adv330B0Span2p119_4_0.Valid model_adv330B0Span2p119_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p119_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p119_4 : tree_adv330B0Span2p119_4.Valid model_adv330B0Span2p119_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p119_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p119_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_4.orders model_adv330B0Span2p119_4.signs := by
    simpa only [model_adv330B0Span2p119_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_4.orders model_adv330B0Span2p119_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_4.orders model_adv330B0Span2p119_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p119_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_4.extra.bound := by
    simp only [model_adv330B0Span2p119_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_4.signs i (model_adv330B0Span2p119_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_4 valid_adv330B0Span2p119_4
private def model_adv330B0Span2p119_5 : ChartReplay 64 29 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 771111942625510433212732101925123113693080934745127902784190388020349387971791642995526223759980482337306074220450063206857656429404344156816250452852150980900026045495738113768122996655089915579970316565076095411436564282740921001899507445218393232509213740324100502051236254877058194559029349196545985610071526832914822782141946197534151415842344774648677446121222312419175719080841421386376689915939252508527468936524509795353054665133349957387808615143522481866308213981208605452292506586010896356490841704116822806035650665470881292880948301494400653332837764531505663067817044412731616000296879182538156446627201134831168078206420524120110023442107409381614730955644324359559911922728217505927354607093032917420680721361225584109693500921251977 j.val
  caps := ![cap_adv330B0Span2p119_0_1,cap_adv330B0Span2p119_0_0,cap_adv330B0Span2p119_0_4,cap_adv330B0Span2p119_1_3,cap_adv330B0Span2p119_0_3,cap_adv330B0Span2p119_1_0,cap_adv330B0Span2p119_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_5_0 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3641480328416708182239919356090998021771138233143164712402638489156068693839303637778473549894638415233093803107536896346978391419635744711778633191421545307724840107660817889728239871694698270463288000099255088799659392150975847959167456661111040 (-1048534400358124533/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_5_1 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3617548564147788301336455240939963845220592794479729890437054570237434318186128547566128114556877683775691333719811152148834680080756135872199286948086370982780087955770716742828061944089037538028541306946689020705746387068571110445457029462130944 (-2083286836345422309/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_5_2 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3566655438880528942611985315499952108439107327243141978587127999806935138405364264625675238966396085533742092128374793858366612093226628265309753154391139562370337644648717102601052071518038851604416897229250962707646797019621875004497968044298369 (-1026989152845513807603/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_5_3 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3520223449691249645747776703598721983799496900925802170675671204698266672620579132929786635162903937765319562997518186812657939372745260476054183541255821428303693252549197533363915393429715829577398815527989886522719182363122592298274580604289284 (-25340486532034273587/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_5_4 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 3450938716412332060129215117438381887870661643511716814486034328487766786196696113079598683449807470030649804254349755270437256127259802936754213221727934848520479602056090195325707912813335436884606023346743479476578195611439196804649792614330496 (-248417373598083566523/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_5_5 : ReplayLeaf 29 7 := (decodeReplayLeaf 16 2942792205688308675988079926573635969398348053704115613506187707801494093162745558309083492134086418251946560481688216334813892434983656029406510725125130210928126361664805622045634840930580370665609597562115153703294590698924120054054408401187078 (-519598952149215839811/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_5 : ChartTree 29 7 :=
  .split 0 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p119_5_0)
        (.leaf leaf_adv330B0Span2p119_5_1))
      (.leaf leaf_adv330B0Span2p119_5_2))
    (.split 2 false
      (.leaf leaf_adv330B0Span2p119_5_3)
      (.split 0 true
        (.leaf leaf_adv330B0Span2p119_5_4)
        (.leaf leaf_adv330B0Span2p119_5_5)))

private theorem support_adv330B0Span2p119_5 : ∀ j, ((model_adv330B0Span2p119_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_5_0_valid : leaf_adv330B0Span2p119_5_0.Valid model_adv330B0Span2p119_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p119_5_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_5_1_valid : leaf_adv330B0Span2p119_5_1.Valid model_adv330B0Span2p119_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p119_5_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_5_2_valid : leaf_adv330B0Span2p119_5_2.Valid model_adv330B0Span2p119_5 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_5) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p119_5_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_5_3_valid : leaf_adv330B0Span2p119_5_3.Valid model_adv330B0Span2p119_5 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_5) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p119_5_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_5_4_valid : leaf_adv330B0Span2p119_5_4.Valid model_adv330B0Span2p119_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv330B0Span2p119_5_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_5_5_valid : leaf_adv330B0Span2p119_5_5.Valid model_adv330B0Span2p119_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv330B0Span2p119_5_5 (by decide +kernel)

private theorem valid_adv330B0Span2p119_5 : tree_adv330B0Span2p119_5.Valid model_adv330B0Span2p119_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p119_5_0_valid,leaf_adv330B0Span2p119_5_1_valid⟩,leaf_adv330B0Span2p119_5_2_valid⟩,⟨leaf_adv330B0Span2p119_5_3_valid,⟨leaf_adv330B0Span2p119_5_4_valid,leaf_adv330B0Span2p119_5_5_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p119_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_5.orders model_adv330B0Span2p119_5.signs := by
    simpa only [model_adv330B0Span2p119_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_5.orders model_adv330B0Span2p119_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_5.orders model_adv330B0Span2p119_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p119_0_1_valid
    · exact cap_adv330B0Span2p119_0_0_valid
    · exact cap_adv330B0Span2p119_0_4_valid
    · exact cap_adv330B0Span2p119_1_3_valid
    · exact cap_adv330B0Span2p119_0_3_valid
    · exact cap_adv330B0Span2p119_1_0_valid
    · exact cap_adv330B0Span2p119_0_5_valid
  have hExtra : model_adv330B0Span2p119_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_5.extra.bound := by
    simp only [model_adv330B0Span2p119_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_5.signs i (model_adv330B0Span2p119_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_5 valid_adv330B0Span2p119_5
private def cap_adv330B0Span2p119_6_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_6_2_valid : cap_adv330B0Span2p119_6_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_6_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_6_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_6_3_valid : cap_adv330B0Span2p119_6_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_6_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_6_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_6_5_valid : cap_adv330B0Span2p119_6_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_6_5) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p119_6_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p119_6_6_valid : cap_adv330B0Span2p119_6_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p119_6_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p119_6 : ChartReplay 64 39 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 24271820673178538495397509011014603266848655051415517468641033095926337095028915037668082693924923270681634385496057072036473094124598801823547911066004278394579548704699219783553795470579116923636250675115209711748067742086966344759402543700345346304107333899429984552678241430041387179124632047174048378024376509041033520718013862858408343387687119309545548409215312078781477387651549218627878415455367339994588199777893170561411379483923748133613533958626981193635683861471551550033675911498696297933818980875455735748547019877695673302474399071246392947358432379839886393464989700765589490589822268386082342692144115162726661551520324125645824773681720555402184276444655764368311865707707190701387507921972238510769457966103499527910769417714996465145779614219249099379893921229570167675254086397009576817250318740246380715425563446954044898185670657551435831461350993262341502736183512065721847497518236976749164701052786220165906268724323252758027803546362753158173683488743229518591904846252529070719611 j.val
  caps := ![cap_adv330B0Span2p119_2_1,cap_adv330B0Span2p119_0_0,cap_adv330B0Span2p119_6_2,cap_adv330B0Span2p119_6_3,cap_adv330B0Span2p119_2_2,cap_adv330B0Span2p119_6_5,cap_adv330B0Span2p119_6_6,cap_adv330B0Span2p119_2_3,cap_adv330B0Span2p119_0_4,cap_adv330B0Span2p119_1_3,cap_adv330B0Span2p119_0_2,cap_adv330B0Span2p119_0_3,cap_adv330B0Span2p119_1_0]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_6_0 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3640725253922978733768450237732290132858372702751357112284068437793590696390468251072851464987657009864803734389698853585700951055790039783341662213351795435363295005897087778022842665647836297035703902500412554878281158322145322093726626478194944 (-262079240610220539/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_1 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3506173031638573381479129789052733853336698203135551100922294256222614963251053151564200722517831706253872428604811263381144009580954878617965863581721856108288902030486813029629900287729651857004068142447043508582923454178781739400185058559201410 (-403829500381382691/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_2 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3620951725967038296958397122872185707509666820701274635510633085776181251858001732064132290641427176469057581291774037131247469061120987092223861960661582647269939038489814090476010111360331704665660436878770434823196460198608581866825196029247747 (-65163958520582709/15625000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_3 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3536746711315130491338867723115451846899943581463985099644570278074654339524105307402505094309380720127185175812079823694341541779988785866440074279961336674559318126715506751285624495347819230583500403629164618414208452932226135065512255111692416 (-40735088242194801/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_4 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3596168200995112204475911796361087409919136802761913688143989337651093461983251961139779659654792499020829258974614739886883562208115218241988168869294728060468613595533821248408921716685644975840659068022700339794280907620487319220753847376052481 (-258871781399158161/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_5 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3286386862772017685217195842077514269075600734142536036467093426491251906900398225591611070700135827422263543163209983924694032647639680320178236649170054517405030694318947266198120147101215801578944144816844480456693088497019199696867726621323394 (-946288157284941087/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_6 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3091247993426278946448257682749168997994371564406935147105694914006273563314103703057588960929750796853627254242379169351713226071770564954463418976285560620835218903979026639868886671069733671967295524806878384547810130228757584433138337320890498 (-890099504751700713/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_7 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3382807028691676817148226576669553754092138679891357665016719386319154320989814012261408915463543514937328894372142663612317767740198795678053609605853909897700905245779695782799468490945864415096591374476623341899250222353941691843074373292314754 (-243512880695187027/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_8 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3471368418663558891975581524892749019739505894836992519012917171067379625344925167119409347354231922748772030758165897129084745897699290996870498071147301016597692978775688841093475841594137100438658999122498227137604126652895699374691939540250752 (-999552042310463121/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_9 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3615031571027895446571390613716471935592506636157552900309525588742671829725944016011756405565290641384626950320815454000937428426531700485951894949271536389631494880281956032041643205930624392081633799964539904812810736431439595523930661849882756 (-32528708737766181/7812500000000000:ℚ) true)
private def leaf_adv330B0Span2p119_6_10 : ReplayLeaf 39 13 := (decodeReplayLeaf 16 3632927349653833013465096444878420472205062941071533074173486297989117263241119547224921979287785051559117064078639278283665108786505833886272461634719282880717043956458510190421803429176186929894035793045630355367335507377911922705895641641169030 (-2092143256340203059/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_6 : ChartTree 39 13 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_adv330B0Span2p119_6_0)
                      (.leaf leaf_adv330B0Span2p119_6_1))
                    (.leaf leaf_adv330B0Span2p119_6_2))
                  (.leaf leaf_adv330B0Span2p119_6_3))
                (.leaf leaf_adv330B0Span2p119_6_4))
              (.leaf leaf_adv330B0Span2p119_6_5))
            (.leaf leaf_adv330B0Span2p119_6_6))
          (.leaf leaf_adv330B0Span2p119_6_7))
        (.leaf leaf_adv330B0Span2p119_6_8))
      (.leaf leaf_adv330B0Span2p119_6_9))
    (.leaf leaf_adv330B0Span2p119_6_10)

private theorem support_adv330B0Span2p119_6 : ∀ j, ((model_adv330B0Span2p119_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_6_0_valid : leaf_adv330B0Span2p119_6_0.Valid model_adv330B0Span2p119_6 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false) leaf_adv330B0Span2p119_6_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_1_valid : leaf_adv330B0Span2p119_6_1.Valid model_adv330B0Span2p119_6 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p119_6_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_2_valid : leaf_adv330B0Span2p119_6_2.Valid model_adv330B0Span2p119_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p119_6_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_3_valid : leaf_adv330B0Span2p119_6_3.Valid model_adv330B0Span2p119_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p119_6_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_4_valid : leaf_adv330B0Span2p119_6_4.Valid model_adv330B0Span2p119_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p119_6_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_5_valid : leaf_adv330B0Span2p119_6_5.Valid model_adv330B0Span2p119_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p119_6_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_6_valid : leaf_adv330B0Span2p119_6_6.Valid model_adv330B0Span2p119_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p119_6_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_7_valid : leaf_adv330B0Span2p119_6_7.Valid model_adv330B0Span2p119_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p119_6_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_8_valid : leaf_adv330B0Span2p119_6_8.Valid model_adv330B0Span2p119_6 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B0Span2p119_6_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_9_valid : leaf_adv330B0Span2p119_6_9.Valid model_adv330B0Span2p119_6 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p119_6_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_6_10_valid : leaf_adv330B0Span2p119_6_10.Valid model_adv330B0Span2p119_6 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_6) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p119_6_10 (by decide +kernel)

private theorem valid_adv330B0Span2p119_6 : tree_adv330B0Span2p119_6.Valid model_adv330B0Span2p119_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p119_6_0_valid,leaf_adv330B0Span2p119_6_1_valid⟩,leaf_adv330B0Span2p119_6_2_valid⟩,leaf_adv330B0Span2p119_6_3_valid⟩,leaf_adv330B0Span2p119_6_4_valid⟩,leaf_adv330B0Span2p119_6_5_valid⟩,leaf_adv330B0Span2p119_6_6_valid⟩,leaf_adv330B0Span2p119_6_7_valid⟩,leaf_adv330B0Span2p119_6_8_valid⟩,leaf_adv330B0Span2p119_6_9_valid⟩,leaf_adv330B0Span2p119_6_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p119_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_6.orders model_adv330B0Span2p119_6.signs := by
    simpa only [model_adv330B0Span2p119_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_6.orders model_adv330B0Span2p119_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_6.orders model_adv330B0Span2p119_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p119_2_1_valid
    · exact cap_adv330B0Span2p119_0_0_valid
    · exact cap_adv330B0Span2p119_6_2_valid
    · exact cap_adv330B0Span2p119_6_3_valid
    · exact cap_adv330B0Span2p119_2_2_valid
    · exact cap_adv330B0Span2p119_6_5_valid
    · exact cap_adv330B0Span2p119_6_6_valid
    · exact cap_adv330B0Span2p119_2_3_valid
    · exact cap_adv330B0Span2p119_0_4_valid
    · exact cap_adv330B0Span2p119_1_3_valid
    · exact cap_adv330B0Span2p119_0_2_valid
    · exact cap_adv330B0Span2p119_0_3_valid
    · exact cap_adv330B0Span2p119_1_0_valid
  have hExtra : model_adv330B0Span2p119_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_6.extra.bound := by
    simp only [model_adv330B0Span2p119_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_6.signs i (model_adv330B0Span2p119_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_6 valid_adv330B0Span2p119_6

private def model_adv330B0Span2p119_7 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 44519757120967255984413383914881368350147566667344053222509894408363824051021930309567886750981835331457747255481465967659788454469773256050135641981148008 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_7_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3637486734756972155700473882970530042426092050446629200653828292130887172492506617246139242208873035921489110118813676219177180351901982598012351183133487299722379843907950403607420704629505642250055651836730362349008780667215998587601268051439650 (-1047384455214095517/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_7 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p119_7_0

private theorem support_adv330B0Span2p119_7 : ∀ j, ((model_adv330B0Span2p119_7.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_7_0_valid : leaf_adv330B0Span2p119_7_0.Valid model_adv330B0Span2p119_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p119_7_0 (by decide +kernel)

private theorem valid_adv330B0Span2p119_7 : tree_adv330B0Span2p119_7.Valid model_adv330B0Span2p119_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p119_7_0_valid

theorem middlePrimal_replay_adv330B0Span2p119_7 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_7.orders model_adv330B0Span2p119_7.signs := by
    simpa only [model_adv330B0Span2p119_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_7.orders model_adv330B0Span2p119_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_7.orders model_adv330B0Span2p119_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_7.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p119_7.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_7.extra.bound := by
    simp only [model_adv330B0Span2p119_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_7.signs i (model_adv330B0Span2p119_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_7 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_7 valid_adv330B0Span2p119_7
private def model_adv330B0Span2p119_8 : ChartReplay 64 10 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1447777935100045531502803730334659477386828865326352177546471191399295893150713420341249242796068500461194773320586385981159703365681607462020343528087829146993703293642908962460852765843155181780017687327055984010049493275332576476444449230651566184347454460 j.val
  caps := ![cap_adv330B0Span2p119_0_0,cap_adv330B0Span2p119_0_2,cap_adv330B0Span2p119_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p119_8_0 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3637075193241192755108842186120627817009555686384614038264393133446395469076171265264443421630884995527576082284688812946896732030822942040049979537943226143045175253930752435325028169981436047363392825194469959761352086885426111057587002237157632 (-2094531904464805779/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_8_1 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3417048663291876876038492538285702039585385363135540376364272928477210624184066118694907148776885838462144831755524493813926269741906227617215337922117930462736235529381592085446509985331370630723117415471211940555209143971504448044309824307118210 (-1967822246781663429/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p119_8_2 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3492292074921444744856817888128440743251273353660322879794258547951248115594129090175354573799422092769107976800260990040827478863932775223873227029142226683584386585500998775018120837198700186172761146547317732981275020541560243749446845242441986 (-1005576844186448013507/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p119_8 : ChartTree 10 3 :=
  .split 0 false
    (.split 0 true
      (.leaf leaf_adv330B0Span2p119_8_0)
      (.leaf leaf_adv330B0Span2p119_8_1))
    (.leaf leaf_adv330B0Span2p119_8_2)

private theorem support_adv330B0Span2p119_8 : ∀ j, ((model_adv330B0Span2p119_8.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p119_8_0_valid : leaf_adv330B0Span2p119_8_0.Valid model_adv330B0Span2p119_8 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p119_8_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_8_1_valid : leaf_adv330B0Span2p119_8_1.Valid model_adv330B0Span2p119_8 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p119_8_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p119_8_2_valid : leaf_adv330B0Span2p119_8_2.Valid model_adv330B0Span2p119_8 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p119_8) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv330B0Span2p119_8_2 (by decide +kernel)

private theorem valid_adv330B0Span2p119_8 : tree_adv330B0Span2p119_8.Valid model_adv330B0Span2p119_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p119_8_0_valid,leaf_adv330B0Span2p119_8_1_valid⟩,leaf_adv330B0Span2p119_8_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p119_8 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p119_8.orders model_adv330B0Span2p119_8.signs := by
    simpa only [model_adv330B0Span2p119_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p119_8.orders model_adv330B0Span2p119_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p119_8.orders model_adv330B0Span2p119_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p119_8.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p119_0_0_valid
    · exact cap_adv330B0Span2p119_0_2_valid
    · exact cap_adv330B0Span2p119_0_3_valid
  have hExtra : model_adv330B0Span2p119_8.extra.eval (chartPoint p X)≤model_adv330B0Span2p119_8.extra.bound := by
    simp only [model_adv330B0Span2p119_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p119_8.signs i (model_adv330B0Span2p119_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p119_8 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p119_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p119_8 valid_adv330B0Span2p119_8
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p119_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_6 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_7 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p119_8 p ha hb X h

#print axioms solution
