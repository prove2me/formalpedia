-- Prove2me | solution 1 for Hlawka330.advB0Span2p40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:01:01.210952+00:00
-- url     : https://prove2.me/submissions/76d5d847-e6cf-446a-9faa-28a40c0255c0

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
private def cap_adv330B0Span2p40_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_0_valid : cap_adv330B0Span2p40_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_1_valid : cap_adv330B0Span2p40_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_2_valid : cap_adv330B0Span2p40_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_3_valid : cap_adv330B0Span2p40_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_4_valid : cap_adv330B0Span2p40_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_5_valid : cap_adv330B0Span2p40_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_6_valid : cap_adv330B0Span2p40_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p40_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_0_7_valid : cap_adv330B0Span2p40_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p40_0 : ChartReplay 64 29 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2565817535931800931507711242625264535926852342724826419022730121210314647303680367485417441897777905813377394883816159660143067869922210560152661143933990902350085742142219547068315638737837542890134675920057789022292225495836620340468759819139092193769034774313284852767245550359495387611935041994172365774244489300765505902370975453920041491942889241047633592883691288340607464557328298261270610139372942758043463719864933450888489635216388199946179039327282034275787442351473421258667013917932035054441603114107869027658285715033650670831759756846507178690056907272936615485627674348391513115415179745708829986728845111562037189529861501277117762605671388922931226984915907973163159428339408941228947320843198169438880137046424647298848238526223140 j.val
  caps := ![cap_adv330B0Span2p40_0_0,cap_adv330B0Span2p40_0_1,cap_adv330B0Span2p40_0_2,cap_adv330B0Span2p40_0_3,cap_adv330B0Span2p40_0_4,cap_adv330B0Span2p40_0_5,cap_adv330B0Span2p40_0_6,cap_adv330B0Span2p40_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p40_0_0 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 358317373200773730730891740971688448472743450275159338551357674945936748657957272224995512313285237596998263535766719192072037282680356578325465391454178387613122571112121752952868301435503096635906600880528951219541522264574807137613929554235648 (-1034940131143125751959/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_1 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 2709114270628103230286727337521190564572967155155193849365224329773800726224653658247564065711821883219293492878953230175776089084016703548677666731124250589476759381707473123899072032307931856807157680350920087619886935906212415955360332242096258 (-39423610616902173813/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_2 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 436773908238253893766192808393318157465891894465325067603844379274903137265041867149279711895768810977204825263817351745176115136015169470368076640993996562804747045069960867953552016275189239626671530103035343243307397883058959393458119413166339 (-40936509310443993/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_3 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 1555519408631617104878896251869182329216448931368500425003599365263374044115723867883659262226164678051491960330910064442668875564197473869582601065304907068274894347397940178595819012527687586106453389066184489239991836474149755321985157400514820 (-417888913325527459119/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_4 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 676444929645461290944326169756411145823381876924586120807080758312103440297720293163613028388902854727829072615505055223741139468924033469308497337030102832109177424943169199715233948238852267925895593114042106383945153632908437373956585447154181 (-2074781258331525943971/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_5 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 890302556460970302917419142088330880498786139343517768049655694780782129671687870605079004378634253746773676771341043624899166558591788877548628826999070716746008333475321837311484775361615235584460209079613940818492378380670446146100207210279171 (-64726439959847103153/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_6 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 616604318792669678202762192092000040933305794421329139971810608441753643626794029113700203206020802559702386971575794323746722048468414558549342595708701609068928646589649039524573554613669558482965857475622652609703293770732777474164295859183875 (-412851751753518233607/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_7 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 2124289188402491745023682078486305046085341823165693075617590563727308009543400747989473767781830521719840393255550926507467653329101975795760336914534388749917435120221777158263711296624382739690466713360289711518112971421539938380079021049958528 (-2058539059184334832263/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_0_8 : ReplayLeaf 29 8 := (decodeReplayLeaf 16 3344316879114337770219887174372874934417854458809209340654690683635241043150760942427420319397173846831063118447474159460400032794582036283615316397697254369950568498351531379926458316327932876716579156718106689738269451055886238655681566554878470 (-19259372338549662723/5000000000000000000:ℚ) true)

private def tree_adv330B0Span2p40_0 : ChartTree 29 8 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv330B0Span2p40_0_0)
          (.leaf leaf_adv330B0Span2p40_0_1))
        (.leaf leaf_adv330B0Span2p40_0_2))
      (.leaf leaf_adv330B0Span2p40_0_3))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p40_0_4)
      (.split 2 true
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv330B0Span2p40_0_5)
            (.leaf leaf_adv330B0Span2p40_0_6))
          (.leaf leaf_adv330B0Span2p40_0_7))
        (.leaf leaf_adv330B0Span2p40_0_8)))

private theorem support_adv330B0Span2p40_0 : ∀ j, ((model_adv330B0Span2p40_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p40_0_0_valid : leaf_adv330B0Span2p40_0_0.Valid model_adv330B0Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv330B0Span2p40_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_1_valid : leaf_adv330B0Span2p40_0_1.Valid model_adv330B0Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p40_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_2_valid : leaf_adv330B0Span2p40_0_2.Valid model_adv330B0Span2p40_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p40_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_3_valid : leaf_adv330B0Span2p40_0_3.Valid model_adv330B0Span2p40_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p40_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_4_valid : leaf_adv330B0Span2p40_0_4.Valid model_adv330B0Span2p40_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p40_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_5_valid : leaf_adv330B0Span2p40_0_5.Valid model_adv330B0Span2p40_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv330B0Span2p40_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_6_valid : leaf_adv330B0Span2p40_0_6.Valid model_adv330B0Span2p40_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p40_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_7_valid : leaf_adv330B0Span2p40_0_7.Valid model_adv330B0Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p40_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_0_8_valid : leaf_adv330B0Span2p40_0_8.Valid model_adv330B0Span2p40_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p40_0_8 (by decide +kernel)

private theorem valid_adv330B0Span2p40_0 : tree_adv330B0Span2p40_0.Valid model_adv330B0Span2p40_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p40_0_0_valid,leaf_adv330B0Span2p40_0_1_valid⟩,leaf_adv330B0Span2p40_0_2_valid⟩,leaf_adv330B0Span2p40_0_3_valid⟩,⟨leaf_adv330B0Span2p40_0_4_valid,⟨⟨⟨leaf_adv330B0Span2p40_0_5_valid,leaf_adv330B0Span2p40_0_6_valid⟩,leaf_adv330B0Span2p40_0_7_valid⟩,leaf_adv330B0Span2p40_0_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p40_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p40_0.orders model_adv330B0Span2p40_0.signs := by
    simpa only [model_adv330B0Span2p40_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p40_0.orders model_adv330B0Span2p40_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p40_0.orders model_adv330B0Span2p40_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p40_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p40_0_0_valid
    · exact cap_adv330B0Span2p40_0_1_valid
    · exact cap_adv330B0Span2p40_0_2_valid
    · exact cap_adv330B0Span2p40_0_3_valid
    · exact cap_adv330B0Span2p40_0_4_valid
    · exact cap_adv330B0Span2p40_0_5_valid
    · exact cap_adv330B0Span2p40_0_6_valid
    · exact cap_adv330B0Span2p40_0_7_valid
  have hExtra : model_adv330B0Span2p40_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p40_0.extra.bound := by
    simp only [model_adv330B0Span2p40_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p40_0.signs i (model_adv330B0Span2p40_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p40_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p40_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p40_0 valid_adv330B0Span2p40_0
private def cap_adv330B0Span2p40_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p40_1_2_valid : cap_adv330B0Span2p40_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p40_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p40_1 : ChartReplay 64 54 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 72705538633669655700791874394743093004575327781593610232391272047783401213739424887127617772390868923348546604630462906828834766553070251296928627304902668777236085995057027978293775145415125371172009429580676538445589901992015019110258933904211547124204304173296272919143529852672777641007379666793334641173522478176163917316749287016776790894121434576879806769430403357246965815103401144684488358195232525231682394125565188545986647855759489700173176021656351095262816921178881779221606233443903692852223220640814952655269263692478077949393097387638182479870003782599134561538228098086649544327754193120506670832401416815140774680762860648138526136107280413496626847529680423075513914572234852204873857475863384146237811426915620246945622679086312158563142331585432273850929738401077623422500966249082382679459054441022982747805928852976081501443034357084621341213072678425609235681664464205100693972615415271317249313902447437704550848447371662149708131833424761369812960191897685774764219239243647322775559653992048548593118405626068166136034657631560704573785677414715678049473273610677762994691920960414957295644457558426854182323563036575062227370333687274732720246642752287803914793276970007129455234007782081291787862101727763393553727791851850547734966834982871003930725780724198993168932639560040735250644856522037751837849155608452576870195095442626865933831556484007152797025752350368 j.val
  caps := ![cap_adv330B0Span2p40_0_0,cap_adv330B0Span2p40_0_5,cap_adv330B0Span2p40_1_2,cap_adv330B0Span2p40_0_2,cap_adv330B0Span2p40_0_3,cap_adv330B0Span2p40_0_6,cap_adv330B0Span2p40_0_7,cap_adv330B0Span2p40_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p40_1_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 200044288650819569272349517596151272470153086171866662471952475825845570404063947491493869972105927773541509681233992717455645313426577213157896382994580389035145032175296756031948316780404226179246943961719200532382719950475698246318347787067648 (-2080619521307303474139/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1036710951204870166414910004437384345945842723651121303960221059028247144642721256236215923958460495044380202901553062651549018209246739350738539581028443811428885566823945332895507505896501533630162262513847281795011864384110223777325852798386433 (-1045194593560420272717/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1019513204292943049933008290906031744094736410237969326256678928835852944670236603356802237060151162427668234887706742362767493045914564417431664755911545047157386532269640710978504327325654596107056186206860589244158625372419416289903404476350722 (-506745851661835154739/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 668211781152982315818835373074441626275417104481072090865450309583938666726130272777189534309972792956722096750010288037940928130043583140051874267837687977229639537546404708876678752351013303222970183451328309378308092864932390330949912419479681 (-2053326789897401519949/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1298756104337635049982316423232012122487249781313324140289112059459814322899586864334468255686296976723431110150282351042647534529846525104088361696715135546595532543826561770257881724877745165345984156971049969630055925538880262999956223446618373 (-1048262722243033815231/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1650329431394255219283539745239805262555709859451331678829804733307452542172072184146594529059495480009019355519708794806381928369714014938203224174748188479039820384887432743985152369191481914938742824513486736972274003260815964325227969605632262 (-2029583318656456939017/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 859822515502717491146800012780411729753638068516910905990508447881566534728317101086229948442362592907823662264568691035402516813707679279692552211081857401203761729857274278279547059050125642797061086744318222429590661615975079393142873383153793 (-260368379027338347/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1242486710105346566742173033638834735643533525005588230775802583285301858202891143884726340075657080390140488765157558564753335747271992466178020795870587896917284131743089416037115425282751970320373926990621224766117530180033947782090967806542085 (-8334703564710561/2000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 932416797929509666081883115813952141844522710580859310788683838721415898234763229571858726260131343413042650244890400847279936288817503822522634963278360350977127775879779773002349384816637824441641320914755758904000937580064662692666802269171973 (-261721382769820680819/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_9 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3058090458156979351843200856942551728218490388231324692740344346265901025946295357199499726771959720543097258914133414759558296013396623785585781867115324276226763290588109517934676081113294352469589774862234356807058093295748967033995581959631109 (-70444164845215839783/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_10 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 837610239408745824656240970339542906286673145838724295439743292324207119461803493676786452743191293870990297817456932140057271232688088245750304319824472600793971548418031588825732715567507610396044575940823358244638158407417185964100835485028612 (-2097097194911647743459/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_11 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1599261635405172064193201499894682269916833918579780407688748784418636589232311433524631331576464326229680912856237188216046185810252096882658906135031191054001827001302995538911385682747782638359324944481157772325401086608607762506936685239431428 (-2043161626474647539457/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_12 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1007774243024652133741273090011040312698883916312263245587424125816829886475851230073745455936217356071210711970623502528164062539891373820939236586796072186338643645910540611637943246559335115037175850307714550491701447213023829315977331281539335 (-2079392605430791757007/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_13 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 2267243134919257558896843377668433756177373252918670558102500278926750643714452285221424823020535525306772922001998620571801973089543948494440157552128002061619516823183048629222397632485449206586972474522829071832745266664836041290722368234594567 (-252770622629709837987/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_14 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1538392665654628363292779780405658132640544489706463666127092666763321827975255984067836080503435886869712063452496613682853048453707700421375153682097938404439191893989347030772908830601614928116113638837888164170483915979987017455811570565042436 (-2078878983014937314517/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_1_15 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 1383654774819081223683166176347302755755516690610416621358688119729031645186057626123495131317341890991851022167560596178658680433936746747604856532185471483194833992639214744049074828048364470011884325605667937126811919824119063141936510133760263 (-16696921449511853691/4000000000000000000:ℚ) true)

private def tree_adv330B0Span2p40_1 : ChartTree 54 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p40_1_0)
          (.leaf leaf_adv330B0Span2p40_1_1))
        (.leaf leaf_adv330B0Span2p40_1_2))
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p40_1_3)
            (.leaf leaf_adv330B0Span2p40_1_4))
          (.leaf leaf_adv330B0Span2p40_1_5))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p40_1_6)
          (.split 2 true
            (.leaf leaf_adv330B0Span2p40_1_7)
            (.split 1 true
              (.leaf leaf_adv330B0Span2p40_1_8)
              (.leaf leaf_adv330B0Span2p40_1_9))))))
    (.split 2 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p40_1_10)
          (.leaf leaf_adv330B0Span2p40_1_11))
        (.split 2 true
          (.leaf leaf_adv330B0Span2p40_1_12)
          (.leaf leaf_adv330B0Span2p40_1_13)))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p40_1_14)
        (.leaf leaf_adv330B0Span2p40_1_15)))

private theorem support_adv330B0Span2p40_1 : ∀ j, ((model_adv330B0Span2p40_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p40_1_0_valid : leaf_adv330B0Span2p40_1_0.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p40_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_1_valid : leaf_adv330B0Span2p40_1_1.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p40_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_2_valid : leaf_adv330B0Span2p40_1_2.Valid model_adv330B0Span2p40_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p40_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_3_valid : leaf_adv330B0Span2p40_1_3.Valid model_adv330B0Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p40_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_4_valid : leaf_adv330B0Span2p40_1_4.Valid model_adv330B0Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p40_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_5_valid : leaf_adv330B0Span2p40_1_5.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p40_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_6_valid : leaf_adv330B0Span2p40_1_6.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p40_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_7_valid : leaf_adv330B0Span2p40_1_7.Valid model_adv330B0Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv330B0Span2p40_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_8_valid : leaf_adv330B0Span2p40_1_8.Valid model_adv330B0Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p40_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_9_valid : leaf_adv330B0Span2p40_1_9.Valid model_adv330B0Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p40_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_10_valid : leaf_adv330B0Span2p40_1_10.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p40_1_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_11_valid : leaf_adv330B0Span2p40_1_11.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p40_1_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_12_valid : leaf_adv330B0Span2p40_1_12.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_adv330B0Span2p40_1_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_13_valid : leaf_adv330B0Span2p40_1_13.Valid model_adv330B0Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p40_1_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_14_valid : leaf_adv330B0Span2p40_1_14.Valid model_adv330B0Span2p40_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p40_1_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_1_15_valid : leaf_adv330B0Span2p40_1_15.Valid model_adv330B0Span2p40_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_adv330B0Span2p40_1_15 (by decide +kernel)

private theorem valid_adv330B0Span2p40_1 : tree_adv330B0Span2p40_1.Valid model_adv330B0Span2p40_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p40_1_0_valid,leaf_adv330B0Span2p40_1_1_valid⟩,leaf_adv330B0Span2p40_1_2_valid⟩,⟨⟨⟨leaf_adv330B0Span2p40_1_3_valid,leaf_adv330B0Span2p40_1_4_valid⟩,leaf_adv330B0Span2p40_1_5_valid⟩,⟨leaf_adv330B0Span2p40_1_6_valid,⟨leaf_adv330B0Span2p40_1_7_valid,⟨leaf_adv330B0Span2p40_1_8_valid,leaf_adv330B0Span2p40_1_9_valid⟩⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B0Span2p40_1_10_valid,leaf_adv330B0Span2p40_1_11_valid⟩,⟨leaf_adv330B0Span2p40_1_12_valid,leaf_adv330B0Span2p40_1_13_valid⟩⟩,⟨leaf_adv330B0Span2p40_1_14_valid,leaf_adv330B0Span2p40_1_15_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p40_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p40_1.orders model_adv330B0Span2p40_1.signs := by
    simpa only [model_adv330B0Span2p40_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p40_1.orders model_adv330B0Span2p40_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p40_1.orders model_adv330B0Span2p40_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p40_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p40_0_0_valid
    · exact cap_adv330B0Span2p40_0_5_valid
    · exact cap_adv330B0Span2p40_1_2_valid
    · exact cap_adv330B0Span2p40_0_2_valid
    · exact cap_adv330B0Span2p40_0_3_valid
    · exact cap_adv330B0Span2p40_0_6_valid
    · exact cap_adv330B0Span2p40_0_7_valid
    · exact cap_adv330B0Span2p40_0_4_valid
  have hExtra : model_adv330B0Span2p40_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p40_1.extra.bound := by
    simp only [model_adv330B0Span2p40_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p40_1.signs i (model_adv330B0Span2p40_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p40_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p40_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p40_1 valid_adv330B0Span2p40_1
private def model_adv330B0Span2p40_2 : ChartReplay 64 22 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 131731814868243463838160429859764625207798569630099563423125902544415416402994579190991554050462003093272557865369732087110749306009610790448670298900638175365212406709536420934514609821373459182595885064334540939207036713823684054672174190063086457513135143211871099183646067382572138434522353467454123216184047027739717115971968165156462152630584126387553286807588633790249021548062942852417656434169643523824677834512730279418566389343131137105495653342040598288939989371196468048006354132384128874320354724912346946730239467317090750275773098346328934870061139480789 j.val
  caps := ![cap_adv330B0Span2p40_0_0,cap_adv330B0Span2p40_0_1,cap_adv330B0Span2p40_0_2,cap_adv330B0Span2p40_0_3,cap_adv330B0Span2p40_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p40_2_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 347049731155776888494391022956906712590782816711082581444640184701683820291518952536600671655482838597074733416209457380189091388940648120219736787241553405939563478252139938023424972217036374625574889707579659854401777436231028555689508388339968 (-1033369545196377460161/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_2_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3217590457362583851840581955170879261238407888804534084022821856709974029572253583066278989670996308835761947348550134553850892119535078632504044772574018934396534715876298616010086695788499585336392778745567274518275385359180123157743243625648384 (-981684554096717516853/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_2_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1341457964578071738021758947733184413939888118821101542098683024590128336693536523874858442435525316617699524136510007364604804120463925241640304054611587955960446314478666363982749012611931364477848932149747269481714903305170315057967600022487170 (-40201036152798153/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_2_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1188360222964493160408335306801993551175970471945099859904343276885119546556965471409372423699244410936748120972248954768873775477907022842201978560691406028283641941098676529165449374397740397937806086914841787115059508766417198541926260755771652 (-208054138723316549877/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_2_4 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1429165796608682179315723981411262087480656240280679660073651614619671509377507948840824422000499401939240266196630328493834718706156739043673726879975024561669187431647140144791323718134119911524982786515820335794133282667529104223882088270844163 (-1043464736007570756561/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p40_2_5 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 1136388390081128042451444035010691821440719948633256001072927331946153733469573711566583899827984180969871376158420919473394167298617169913968429257192830310372719116008432803129084301425765265315141320547962808160930322317489376442535443694514304 (-1030994575520513388207/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p40_2 : ChartTree 22 5 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p40_2_0)
          (.leaf leaf_adv330B0Span2p40_2_1))
        (.leaf leaf_adv330B0Span2p40_2_2))
      (.leaf leaf_adv330B0Span2p40_2_3))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p40_2_4)
      (.leaf leaf_adv330B0Span2p40_2_5))

private theorem support_adv330B0Span2p40_2 : ∀ j, ((model_adv330B0Span2p40_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p40_2_0_valid : leaf_adv330B0Span2p40_2_0.Valid model_adv330B0Span2p40_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p40_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_2_1_valid : leaf_adv330B0Span2p40_2_1.Valid model_adv330B0Span2p40_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p40_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_2_2_valid : leaf_adv330B0Span2p40_2_2.Valid model_adv330B0Span2p40_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p40_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_2_3_valid : leaf_adv330B0Span2p40_2_3.Valid model_adv330B0Span2p40_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p40_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_2_4_valid : leaf_adv330B0Span2p40_2_4.Valid model_adv330B0Span2p40_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p40_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p40_2_5_valid : leaf_adv330B0Span2p40_2_5.Valid model_adv330B0Span2p40_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p40_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p40_2_5 (by decide +kernel)

private theorem valid_adv330B0Span2p40_2 : tree_adv330B0Span2p40_2.Valid model_adv330B0Span2p40_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p40_2_0_valid,leaf_adv330B0Span2p40_2_1_valid⟩,leaf_adv330B0Span2p40_2_2_valid⟩,leaf_adv330B0Span2p40_2_3_valid⟩,⟨leaf_adv330B0Span2p40_2_4_valid,leaf_adv330B0Span2p40_2_5_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p40_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p40_2.orders model_adv330B0Span2p40_2.signs := by
    simpa only [model_adv330B0Span2p40_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p40_2.orders model_adv330B0Span2p40_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p40_2.orders model_adv330B0Span2p40_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p40_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p40_0_0_valid
    · exact cap_adv330B0Span2p40_0_1_valid
    · exact cap_adv330B0Span2p40_0_2_valid
    · exact cap_adv330B0Span2p40_0_3_valid
    · exact cap_adv330B0Span2p40_0_4_valid
  have hExtra : model_adv330B0Span2p40_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p40_2.extra.bound := by
    simp only [model_adv330B0Span2p40_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p40_2.signs i (model_adv330B0Span2p40_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p40_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p40_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p40_2 valid_adv330B0Span2p40_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p40_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p40_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p40_2 p ha hb X h

#print axioms solution
