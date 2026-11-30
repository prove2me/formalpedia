-- Prove2me | solution 1 for Hlawka330.advB0Span2p114
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:36:23.223864+00:00
-- url     : https://prove2.me/submissions/6a0f64b1-eecd-466f-8d7c-43858b8e69c6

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
private def cap_adv330B0Span2p114_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_0_valid : cap_adv330B0Span2p114_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_1_valid : cap_adv330B0Span2p114_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_2_valid : cap_adv330B0Span2p114_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_3_valid : cap_adv330B0Span2p114_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_4_valid : cap_adv330B0Span2p114_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_5_valid : cap_adv330B0Span2p114_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_0_6_valid : cap_adv330B0Span2p114_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p114_0 : ChartReplay 64 31 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 7896691247695665838096098214352850316743132784872382779259159398914754383206557000305831849843077741791005947553075520199428617937319226159278772734060621842715176303203489165785760619179119101547323571974478303945562637431246154638416961964280576205404076033608214841579190960898154148321867767730168509251180195895843190665822735591412918961643306617213395713218472256698732827719807441996552537675330928964974468483352460231124359607843739623796435393221202524866219703683578286575752949610440322236618888445150109013161756030380795539758481774333965627010559254834826306983417763956333963213156356882154351408484780619171364447694475561266696893854536326713012269418645318052408375279849941579086598138614424607504373533531348809957129318408341132658962954381597265702948464675067197099165802594269 j.val
  caps := ![cap_adv330B0Span2p114_0_0,cap_adv330B0Span2p114_0_1,cap_adv330B0Span2p114_0_2,cap_adv330B0Span2p114_0_3,cap_adv330B0Span2p114_0_4,cap_adv330B0Span2p114_0_5,cap_adv330B0Span2p114_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p114_0_0 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3639524360151775710811831625504636365219614038668119380477217626480994892169853648174693608581693141378223676733556485319045346032459387731656555882685832478758526544945114695164764645347734292416527565496708274548642744716704888933273272962855040 (-65498198563347303/15625000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_1 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3603554485607683871251578464614563719157958014148702328506906848291442259725743268823429481364356446022459026538250955360489102735274935913439410056238303040599637620522709447687323967499115361871717323320331627944546063489180604322941966451519616 (-41504558177578737/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_2 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3580304864424634411433007227983889072944604912911202758488549988002578094939776803799151966355827739897857424990583018781440503646728399900039904940241683002597792670992293757577070398533532892698982867735920749831841263627116637714989287529083008 (-20618388120484761/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_3 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3298127022199151402370127511972431841827856338458063393214883149397849558176406374041772979706541729482130643804548201168456614201962682685599055944066194297864438871628545092699046385198539841043364902292569382116350484918729046067291243024527488 (-379867445213845209/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_4 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3042360820485267088396658742800351495200824824294838641711556989117953050264123206832135860366041481774875030146957411180641461001213875770827367232999913828701477865275423805611667702246619136458457540934184322599677625187707704185803824729931906 (-35040914371378401/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_5 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3227525069553496272290535351211075891236817597250402655672016309898696837067326026040033922506404107720030515507577495166597698091984793084019990554925835024718751143624147223971127835956296239141928940348551167129272972817663426855959001794330754 (-185867874375060033897/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_6 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3145703844014411996305994485100172551147048107785092523961829163746561238613226310522151730753666146342048832006631291071992403574796846762460772543448804458512260485614840191042895566345406935487632825042513273999269785458024933929354647212155008 (-905779613035829181/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_7 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3543064029863931356777547380155661967119588359757701742236203179426150495725902520083573021392323259379661268231316195397030341141680106173060243749397229539642071757714572356992696993573115353290399041648860205482708773109578637314819475518644354 (-20403924687374601/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_0_8 : ReplayLeaf 31 7 := (decodeReplayLeaf 16 3516054143432433353596550293886278005049682057416627048455050341177356412842950575759150954333665318097072843062630920659067103236864204221110535515705651982728243169522562906389061381929463941936512107212483482622714414577145158162244705830011010 (-2024837863232231817/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p114_0 : ChartTree 31 7 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv330B0Span2p114_0_0)
                  (.leaf leaf_adv330B0Span2p114_0_1))
                (.leaf leaf_adv330B0Span2p114_0_2))
              (.leaf leaf_adv330B0Span2p114_0_3))
            (.leaf leaf_adv330B0Span2p114_0_4))
          (.leaf leaf_adv330B0Span2p114_0_5))
        (.leaf leaf_adv330B0Span2p114_0_6))
      (.leaf leaf_adv330B0Span2p114_0_7))
    (.leaf leaf_adv330B0Span2p114_0_8)

private theorem support_adv330B0Span2p114_0 : ∀ j, ((model_adv330B0Span2p114_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p114_0_0_valid : leaf_adv330B0Span2p114_0_0.Valid model_adv330B0Span2p114_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p114_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_1_valid : leaf_adv330B0Span2p114_0_1.Valid model_adv330B0Span2p114_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p114_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_2_valid : leaf_adv330B0Span2p114_0_2.Valid model_adv330B0Span2p114_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p114_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_3_valid : leaf_adv330B0Span2p114_0_3.Valid model_adv330B0Span2p114_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p114_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_4_valid : leaf_adv330B0Span2p114_0_4.Valid model_adv330B0Span2p114_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p114_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_5_valid : leaf_adv330B0Span2p114_0_5.Valid model_adv330B0Span2p114_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p114_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_6_valid : leaf_adv330B0Span2p114_0_6.Valid model_adv330B0Span2p114_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p114_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_7_valid : leaf_adv330B0Span2p114_0_7.Valid model_adv330B0Span2p114_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p114_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_0_8_valid : leaf_adv330B0Span2p114_0_8.Valid model_adv330B0Span2p114_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p114_0_8 (by decide +kernel)

private theorem valid_adv330B0Span2p114_0 : tree_adv330B0Span2p114_0.Valid model_adv330B0Span2p114_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p114_0_0_valid,leaf_adv330B0Span2p114_0_1_valid⟩,leaf_adv330B0Span2p114_0_2_valid⟩,leaf_adv330B0Span2p114_0_3_valid⟩,leaf_adv330B0Span2p114_0_4_valid⟩,leaf_adv330B0Span2p114_0_5_valid⟩,leaf_adv330B0Span2p114_0_6_valid⟩,leaf_adv330B0Span2p114_0_7_valid⟩,leaf_adv330B0Span2p114_0_8_valid⟩

theorem middlePrimal_replay_adv330B0Span2p114_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p114_0.orders model_adv330B0Span2p114_0.signs := by
    simpa only [model_adv330B0Span2p114_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p114_0.orders model_adv330B0Span2p114_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p114_0.orders model_adv330B0Span2p114_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p114_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p114_0_0_valid
    · exact cap_adv330B0Span2p114_0_1_valid
    · exact cap_adv330B0Span2p114_0_2_valid
    · exact cap_adv330B0Span2p114_0_3_valid
    · exact cap_adv330B0Span2p114_0_4_valid
    · exact cap_adv330B0Span2p114_0_5_valid
    · exact cap_adv330B0Span2p114_0_6_valid
  have hExtra : model_adv330B0Span2p114_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p114_0.extra.bound := by
    simp only [model_adv330B0Span2p114_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p114_0.signs i (model_adv330B0Span2p114_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p114_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p114_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p114_0 valid_adv330B0Span2p114_0
private def cap_adv330B0Span2p114_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_1_2_valid : cap_adv330B0Span2p114_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_1_3_valid : cap_adv330B0Span2p114_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_1_4_valid : cap_adv330B0Span2p114_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_1_5_valid : cap_adv330B0Span2p114_1_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_1_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_1_6_valid : cap_adv330B0Span2p114_1_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_1_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_1_8_valid : cap_adv330B0Span2p114_1_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_1_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p114_1 : ChartReplay 64 43 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 716153738617018786268631500356712959200157244500886352268364007419541443439417296167938084004691367627911106794811075509178376549253807822102361650458614682810503113346944966076177297715819159201168101658648911694558970104330364634722444248735791255028467739673756148941357541770917737153592438965677732934761188306300603350636858678868381857818909066665008031007700501221286579473300984846075036970312798008305148771780955187593413479526933130205929831375674815771086220489568387987366620823834996120204625816013867508640503227553794306342958183288748202889462490937335373924147895369116624710120071634938384391410601715114544336558365176448879560843349370507976922668113593248139419829978646435485383125827308213313460150405560182412319573734209892256824591529555074160298840392090538336633079253473859903531063630739580249360954019453501086794732967727147804717308164438850859377041616263368168456381048289615011169617327375926197046027227860789850877046669792566406733868257174065971299046055904571291843251912269705299741121532696697717758122186898415896168721781459273706123157424145811147619152485914484382 j.val
  caps := ![cap_adv330B0Span2p114_0_0,cap_adv330B0Span2p114_0_1,cap_adv330B0Span2p114_1_2,cap_adv330B0Span2p114_1_3,cap_adv330B0Span2p114_1_4,cap_adv330B0Span2p114_1_5,cap_adv330B0Span2p114_1_6,cap_adv330B0Span2p114_0_6,cap_adv330B0Span2p114_1_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p114_1_0 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3640700587478963150529761889030435286218743168552794862863772612362658620336768585698506871006438305412024385571897741244136272903005084300091644991532722659798794499304002521431911014131917903612204595123714957089322631825577573873894133284786304 (-262077465013282863/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_1 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3522652117666836779736381264135783270888971064408929779014275901219871510921849623318682611430023606871844499544107288974784094443845955406932719656835644050745302123334184998856356128093842345051243502177575457834097906427693054244329589731987584 (-20286375615073047/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_2 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3571997690553177409426422131603731703676089218881135918235060413752029413978988121165921004211254244082600761656725020526934789464450488230666166434539992175843245081211942450290286443404355903070391375810871859002890007529821291690289833436921986 (-128565928304546361/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_3 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3546883161177294587775062395223018763992409491565503869015959829781951278030341716834915268073015227584673955005954366086352016432612538988159515286429298453607609775929365299852556810340956251409004015206789137594192243448317241512069549076271232 (-510647962907827881/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_4 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3610713328415458996514290254907565800881481431578302377159352632907562356119004878700670845344906403215288298706449545326404546783372384918909497468653841446286745140731399211097811850601691147898295725685672849664337897199525709139018098407121024 (-1039675301714493531/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_5 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 2970452900747227703895931935328989233717408423487303257911050521374088536290770234020881411769767135424087022886874287517364371835755424880652673668939672717776441454191584929145514642295755316517615149442812508019467675275888748580844962215415938 (-213829385135019847329/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_6 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3274396210005816673884414557638811170122113589411958283254342278181562437585702225338605814221140149767230496657965020424367392099999242082474016031795129165510060439577466285734850371149748419836474940650862155974519879033574038444964026345607296 (-9428355207523311/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_7 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3350100912790096347602522997020730203184216073294143431562320943971955449704408623738732674412599502134848311390252415954450731756150378483252130634926458276405001533631156384221592748720123961243954352712002445393639954315470471001650588521349248 (-241158521827442811/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_8 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3467937386627733773252012498879341752216754421347947894738048575509397963179621096865718441622734158472163913011219980228309580605864042278959020880442498295227934059407696638462773446586970716086643584407805241195358443182522454827471534502801542 (-499282063775379771/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_9 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3505206195592737005401648573579396614747691319986079080772146604666302596910826494296520516880512246902287868129100112000441082778104291985724117783979097730664531166236242137860286796314517080368863465399633302695883065164217512688252511410118784 (-1009295365102760223/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_1_10 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3611030996790550567197887580812787482582997708197761775570679418030666680453799328894483102313248252773589622476536513874278744255668279468841096914348090447993448323195914419938389145383033319912774567244100152632626683070721546017816584234791042 (-83181338986373211/20000000000000000:ℚ) true)

private def tree_adv330B0Span2p114_1 : ChartTree 43 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.split 2 false
                  (.split 1 true
                    (.split 2 true
                      (.leaf leaf_adv330B0Span2p114_1_0)
                      (.leaf leaf_adv330B0Span2p114_1_1))
                    (.leaf leaf_adv330B0Span2p114_1_2))
                  (.leaf leaf_adv330B0Span2p114_1_3))
                (.leaf leaf_adv330B0Span2p114_1_4))
              (.leaf leaf_adv330B0Span2p114_1_5))
            (.leaf leaf_adv330B0Span2p114_1_6))
          (.leaf leaf_adv330B0Span2p114_1_7))
        (.leaf leaf_adv330B0Span2p114_1_8))
      (.leaf leaf_adv330B0Span2p114_1_9))
    (.leaf leaf_adv330B0Span2p114_1_10)

private theorem support_adv330B0Span2p114_1 : ∀ j, ((model_adv330B0Span2p114_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p114_1_0_valid : leaf_adv330B0Span2p114_1_0.Valid model_adv330B0Span2p114_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv330B0Span2p114_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_1_valid : leaf_adv330B0Span2p114_1_1.Valid model_adv330B0Span2p114_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p114_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_2_valid : leaf_adv330B0Span2p114_1_2.Valid model_adv330B0Span2p114_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p114_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_3_valid : leaf_adv330B0Span2p114_1_3.Valid model_adv330B0Span2p114_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p114_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_4_valid : leaf_adv330B0Span2p114_1_4.Valid model_adv330B0Span2p114_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p114_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_5_valid : leaf_adv330B0Span2p114_1_5.Valid model_adv330B0Span2p114_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p114_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_6_valid : leaf_adv330B0Span2p114_1_6.Valid model_adv330B0Span2p114_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p114_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_7_valid : leaf_adv330B0Span2p114_1_7.Valid model_adv330B0Span2p114_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p114_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_8_valid : leaf_adv330B0Span2p114_1_8.Valid model_adv330B0Span2p114_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p114_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_9_valid : leaf_adv330B0Span2p114_1_9.Valid model_adv330B0Span2p114_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p114_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_1_10_valid : leaf_adv330B0Span2p114_1_10.Valid model_adv330B0Span2p114_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B0Span2p114_1_10 (by decide +kernel)

private theorem valid_adv330B0Span2p114_1 : tree_adv330B0Span2p114_1.Valid model_adv330B0Span2p114_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p114_1_0_valid,leaf_adv330B0Span2p114_1_1_valid⟩,leaf_adv330B0Span2p114_1_2_valid⟩,leaf_adv330B0Span2p114_1_3_valid⟩,leaf_adv330B0Span2p114_1_4_valid⟩,leaf_adv330B0Span2p114_1_5_valid⟩,leaf_adv330B0Span2p114_1_6_valid⟩,leaf_adv330B0Span2p114_1_7_valid⟩,leaf_adv330B0Span2p114_1_8_valid⟩,leaf_adv330B0Span2p114_1_9_valid⟩,leaf_adv330B0Span2p114_1_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p114_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p114_1.orders model_adv330B0Span2p114_1.signs := by
    simpa only [model_adv330B0Span2p114_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p114_1.orders model_adv330B0Span2p114_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p114_1.orders model_adv330B0Span2p114_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p114_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p114_0_0_valid
    · exact cap_adv330B0Span2p114_0_1_valid
    · exact cap_adv330B0Span2p114_1_2_valid
    · exact cap_adv330B0Span2p114_1_3_valid
    · exact cap_adv330B0Span2p114_1_4_valid
    · exact cap_adv330B0Span2p114_1_5_valid
    · exact cap_adv330B0Span2p114_1_6_valid
    · exact cap_adv330B0Span2p114_0_6_valid
    · exact cap_adv330B0Span2p114_1_8_valid
  have hExtra : model_adv330B0Span2p114_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p114_1.extra.bound := by
    simp only [model_adv330B0Span2p114_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p114_1.signs i (model_adv330B0Span2p114_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p114_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p114_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p114_1 valid_adv330B0Span2p114_1
private def cap_adv330B0Span2p114_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_4_valid : cap_adv330B0Span2p114_2_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_2_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_10_valid : cap_adv330B0Span2p114_2_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_2_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_13_valid : cap_adv330B0Span2p114_2_13.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_13) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_2_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(9738273/25000000:ℚ),(7048643/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_15_valid : cap_adv330B0Span2p114_2_15.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_15) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_2_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(34712277/100000000:ℚ),(49711611/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_16_valid : cap_adv330B0Span2p114_2_16.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_16) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_2_17 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_17_valid : cap_adv330B0Span2p114_2_17.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_17) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p114_2_18 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p114_2_18_valid : cap_adv330B0Span2p114_2_18.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p114_2_18) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p114_2 : ChartReplay 64 107 19 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 5787134879139113119848146280595532273697291398851452795137191262754604246862880541129100481534409443778026356234801549856078584209794138386560674398820073120513416695875518579672319735688920296126091274031738830388032449499492521350757618933881442806122531043713924397237442509875960837909825675301094740351326717848486907167356817501269100027972045701307749044640741145781032234675720219486780675382909901769758488753749240011125978498414587618317411562808643041554045989022063169446090408729390794826242247911075168135259124130983864229598169634002352959598261198652645108303271975924842539961613983382139421685187262107594458762462842017465732326773898538807070053174412757370070223442938398334772156804407190290874076752667981007030489701623362211079907704773210892882897871015001999861171848697410105868768691971790149948278114861679027574050860533211433814778702904242172127083799174017481753411920020657819624448233186442735733419728534626692168670907923236345281891349037417384259575681545614073695055400861225362392524313241410913314786068555805951914743131775823023120906067285613787302115522105428955875238171077963138913106549225937275694224710231316687308784048113018757173586103690609254618054994098109899588231769346542935450926618246841470635822626902556761652795523466533992692418628586801037717995412185893969283016461740792556666502348318397303687730360526321762144750284026991846855320416132539523234916475366547709455634690913061939205611459067997035320161405212653936163200785310950602242778644840692699000273169428942033607345681440835298012680730129232843394730305890802189269051190408480503914614442339919576500672311049957820766153093207640778185709963561734811697377903100051279677101563246728074261693453437844694048628531310239671497377140146693293870965114657498188267656506159425898597160484066056160083030752827394912291745866540424424790635358415210040994410950405072562803363747702785611607075942723417695208975476836690769412127583044311510887283811845363614039504926006228520827244546975292589288863481103323416445555475810405040380521431799316353968664205086439814102597895056586605069067977380046564627178087574672690906736008469212814309179391569910748089529281432097240452054075040352844636712023720004495827486440858348923782753145658442716220390124532882847474838640513660736822694086983438780559029699488407970003691831317015593711757609238838256475802081812910050584700091774845360607205714264053019103790090532919364160799519504961114713659135516966106099164266035711659133950528893793138466718849642940400852736766152448761495345930247341271466314220773419721849562517173781614522699203170560626951718629769583472560190940506443126299029915628592817157333951595850269574374367295540862597763594305819436333189869330477371480 j.val
  caps := ![cap_adv330B0Span2p114_1_3,cap_adv330B0Span2p114_0_1,cap_adv330B0Span2p114_0_2,cap_adv330B0Span2p114_1_4,cap_adv330B0Span2p114_2_4,cap_adv330B0Span2p114_0_0,cap_adv330B0Span2p114_0_3,cap_adv330B0Span2p114_1_5,cap_adv330B0Span2p114_1_8,cap_adv330B0Span2p114_0_4,cap_adv330B0Span2p114_2_10,cap_adv330B0Span2p114_0_5,cap_adv330B0Span2p114_0_6,cap_adv330B0Span2p114_2_13,cap_adv330B0Span2p114_1_6,cap_adv330B0Span2p114_2_15,cap_adv330B0Span2p114_2_16,cap_adv330B0Span2p114_2_17,cap_adv330B0Span2p114_2_18]
  extra := asRow 0 0

private def leaf_adv330B0Span2p114_2_0 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3639038116036803085865340701643571000648952522428029574099631529941823919628025993762836577115644647638322273893364522267418910590325285887468700521019737648319227260247453582413466546031288334788562431906153683024956300006762770658310887120732416 (-1047831164883518169/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_1 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3600727898661426717088753092212196827357594945225909138785944783134935680577110720200881681945140798993134316100370991611160744358497674025312552622970216304567677395877014588874145964758412963936316679705069173344932264296569190217694564221419776 (-129600006414227856087/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_2 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3506512787811472591672330331358026573328909685148555702397407681998884643565499744543635333561998491136343027464164417372291678821886450054401021911960000893057553048636804314410031226394273777027555227887481441808964938002924818438507506881867904 (-1009671593057506131/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_3 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3553334152577929830499914084244505440119578451556075271611572123875793032718972167747878619490457348491301543010000022211782407949500079694324008559060601659814174841422018213945200329468192222415146093861750368183967108462318265612573281259520261 (-1023153418086464457/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_4 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3575674683762009213942182248707446126127115122774510681649640863540867259481465137717729859706237968721100348354217740563290429831291547040103794286731174015961259051695763691655098482787368413291680397704245975209200643438229464891370411474977029 (-514793090316855303/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_5 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3296352496858201388078766819820171228252203902213389490754639106269817238769281116748169719953457339831995697396053837531011839208042597139880937492856433767456182699093007675135510574203554268966041802739092685373276547723997074260471454402195586 (-1898315305378734843/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_6 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3517596877131046985387445136486033184460963741008749078744834322846173830603204109708564363206750461164136594646137425462182457291810771952774278413842095625939005715856654973061573198035697474982601859604909259730273205099121933238652837562581256 (-506431589942560671/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_7 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3563063436808785506682180699929880549719387704537710426218756540927209143582202026392205015416532885026934641269982237033227291676679064502318561842679492530923574302597308358044409741683767866244775642263567695478435368148481839388928376096063752 (-1025954868650511489/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_8 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3632379973390915809922107231481754185634851233954028040297059396922566506829132607789395909277832161773869191890856283579176314383990895543953744018839884951649525428291454872289635411374097580283178500254617251880126976252152362743274193952080136 (-2091828043943671167/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_9 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3499955707259333880465184221116177096842637742147279057464647669687139363639399195729586344010095716919343616396225927534233571073166198594546230839605545863028129348943476529946555050872660769952890925050473847189251093908776887903124941227618432 (-62986471010603144109/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_10 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3553602748534304179472026428481183158965795439790345273960724820156845183884229344502872856327876582760034389836418697086190939558353850909697581363194799829753023779876255755081621737444429549659110191138506214233024757937119818574990837071118605 (-2046461520913453371/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_11 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3615417039565365773440453721230038616315882012080168874346156727708918636774944168884668239062727899693380921641816833484190965553915467844169149400060902327517832817897396073770370481240832887731589574554468429112636825528761247424599910022021384 (-1041029669742641871/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_12 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3526952674412868675875793277159944243199013492072649427618752704834822867933397436038585196213364781488196109233088885392436178145593427881436345657281834724789498430184977366225113607402149331589013089026609237238921392726256301845126841198747776 (-2031114202760914683/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_13 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3493997680081967654561853983383658192699159845422315950496018962410663089376397306571611225716471843274045345183960290051037814490072075671258679439864058331945818894462217979289543620997182483929870983819338299003775019149942113050956052941668613 (-2096015425462080057267/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_14 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3587267808261511798209112605768579015767899926552886291411177012572596785197119796253131636246491216356016552667557786557625844986584753886738914850081880311375796297816978318666111798613513189196651385984544412321013671846961550682228449010983041 (-82633946755694740383/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_15 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3590876089665366425138501934583870318335490725858805962107737544786379172591682296590566275799135335698304850455444948104236926657877739239575785922003604890741717517033270293717810003960216233294062176693790016573216372623321117676653760592810112 (-516981650062390036953/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_16 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 2657875085830550245826204149157691127613381976640314008005119989191943344913712590000340035675590091245538830846019881767609367114486936296279998071238612711122987812657808076553885076807071285909402021606977872973986502190722207731125854113267981 (-2063613925228735222911/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_17 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 2703940777023854985101145938988758797514966709708266523291936020725129433995640065780710401331219708763265229356652553498096136364756663455800773682294623753200069765908386959282028507986773869580201714555016823025516879372147170215620298213064973 (-41425033989279411/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_18 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 2350044480439180728073752614011462075709120995400889942019773159406389284928678697446758361778990668526731302951488341524603081318670301245071985503831726847242498739456605789829364086863608922635566306771354853568839959304432527603383553182826765 (-1042580111800402342563/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_19 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 3144315230008765784720844843571836531147512455699554922668206829175280817655619109066899847406244700273316084481955199467789658145957971104335747650330224069482495954484814364563150231947691721258283644945277813232944209612825810518930309544837389 (-101383621734955389/25000000000000000:ℚ) true)
private def leaf_adv330B0Span2p114_2_20 : ReplayLeaf 107 19 := (decodeReplayLeaf 16 2900457190429405113922559086868957264313535751128237435153763756277842970505624792792416967800263229751229903148945276690685955063654976344003296581980630561387712523252937986439764800875304930374780857105072994307088109024378841228940572522348813 (-261024395584344781203/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p114_2 : ChartTree 107 19 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv330B0Span2p114_2_0)
                      (.leaf leaf_adv330B0Span2p114_2_1))
                    (.leaf leaf_adv330B0Span2p114_2_2))
                  (.leaf leaf_adv330B0Span2p114_2_3))
                (.leaf leaf_adv330B0Span2p114_2_4))
              (.leaf leaf_adv330B0Span2p114_2_5))
            (.leaf leaf_adv330B0Span2p114_2_6))
          (.leaf leaf_adv330B0Span2p114_2_7))
        (.leaf leaf_adv330B0Span2p114_2_8))
      (.split 0 true
        (.leaf leaf_adv330B0Span2p114_2_9)
        (.leaf leaf_adv330B0Span2p114_2_10)))
    (.split 2 true
      (.split 0 false
        (.leaf leaf_adv330B0Span2p114_2_11)
        (.leaf leaf_adv330B0Span2p114_2_12))
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p114_2_13)
          (.leaf leaf_adv330B0Span2p114_2_14))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p114_2_15)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv330B0Span2p114_2_16)
              (.split 2 true
                (.leaf leaf_adv330B0Span2p114_2_17)
                (.leaf leaf_adv330B0Span2p114_2_18)))
            (.split 2 false
              (.leaf leaf_adv330B0Span2p114_2_19)
              (.leaf leaf_adv330B0Span2p114_2_20))))))

private theorem support_adv330B0Span2p114_2 : ∀ j, ((model_adv330B0Span2p114_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p114_2_0_valid : leaf_adv330B0Span2p114_2_0.Valid model_adv330B0Span2p114_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p114_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_1_valid : leaf_adv330B0Span2p114_2_1.Valid model_adv330B0Span2p114_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p114_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_2_valid : leaf_adv330B0Span2p114_2_2.Valid model_adv330B0Span2p114_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p114_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_3_valid : leaf_adv330B0Span2p114_2_3.Valid model_adv330B0Span2p114_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p114_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_4_valid : leaf_adv330B0Span2p114_2_4.Valid model_adv330B0Span2p114_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p114_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_5_valid : leaf_adv330B0Span2p114_2_5.Valid model_adv330B0Span2p114_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p114_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_6_valid : leaf_adv330B0Span2p114_2_6.Valid model_adv330B0Span2p114_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p114_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_7_valid : leaf_adv330B0Span2p114_2_7.Valid model_adv330B0Span2p114_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p114_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_8_valid : leaf_adv330B0Span2p114_2_8.Valid model_adv330B0Span2p114_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p114_2_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_9_valid : leaf_adv330B0Span2p114_2_9.Valid model_adv330B0Span2p114_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p114_2_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_10_valid : leaf_adv330B0Span2p114_2_10.Valid model_adv330B0Span2p114_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p114_2_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_11_valid : leaf_adv330B0Span2p114_2_11.Valid model_adv330B0Span2p114_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p114_2_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_12_valid : leaf_adv330B0Span2p114_2_12.Valid model_adv330B0Span2p114_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p114_2_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_13_valid : leaf_adv330B0Span2p114_2_13.Valid model_adv330B0Span2p114_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p114_2_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_14_valid : leaf_adv330B0Span2p114_2_14.Valid model_adv330B0Span2p114_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p114_2_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_15_valid : leaf_adv330B0Span2p114_2_15.Valid model_adv330B0Span2p114_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p114_2_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_16_valid : leaf_adv330B0Span2p114_2_16.Valid model_adv330B0Span2p114_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p114_2_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_17_valid : leaf_adv330B0Span2p114_2_17.Valid model_adv330B0Span2p114_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p114_2_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_18_valid : leaf_adv330B0Span2p114_2_18.Valid model_adv330B0Span2p114_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p114_2_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_19_valid : leaf_adv330B0Span2p114_2_19.Valid model_adv330B0Span2p114_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false) leaf_adv330B0Span2p114_2_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p114_2_20_valid : leaf_adv330B0Span2p114_2_20.Valid model_adv330B0Span2p114_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p114_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true) leaf_adv330B0Span2p114_2_20 (by decide +kernel)

private theorem valid_adv330B0Span2p114_2 : tree_adv330B0Span2p114_2.Valid model_adv330B0Span2p114_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p114_2_0_valid,leaf_adv330B0Span2p114_2_1_valid⟩,leaf_adv330B0Span2p114_2_2_valid⟩,leaf_adv330B0Span2p114_2_3_valid⟩,leaf_adv330B0Span2p114_2_4_valid⟩,leaf_adv330B0Span2p114_2_5_valid⟩,leaf_adv330B0Span2p114_2_6_valid⟩,leaf_adv330B0Span2p114_2_7_valid⟩,leaf_adv330B0Span2p114_2_8_valid⟩,⟨leaf_adv330B0Span2p114_2_9_valid,leaf_adv330B0Span2p114_2_10_valid⟩⟩,⟨⟨leaf_adv330B0Span2p114_2_11_valid,leaf_adv330B0Span2p114_2_12_valid⟩,⟨⟨leaf_adv330B0Span2p114_2_13_valid,leaf_adv330B0Span2p114_2_14_valid⟩,⟨leaf_adv330B0Span2p114_2_15_valid,⟨⟨leaf_adv330B0Span2p114_2_16_valid,⟨leaf_adv330B0Span2p114_2_17_valid,leaf_adv330B0Span2p114_2_18_valid⟩⟩,⟨leaf_adv330B0Span2p114_2_19_valid,leaf_adv330B0Span2p114_2_20_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p114_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p114_2.orders model_adv330B0Span2p114_2.signs := by
    simpa only [model_adv330B0Span2p114_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p114_2.orders model_adv330B0Span2p114_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p114_2.orders model_adv330B0Span2p114_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p114_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p114_1_3_valid
    · exact cap_adv330B0Span2p114_0_1_valid
    · exact cap_adv330B0Span2p114_0_2_valid
    · exact cap_adv330B0Span2p114_1_4_valid
    · exact cap_adv330B0Span2p114_2_4_valid
    · exact cap_adv330B0Span2p114_0_0_valid
    · exact cap_adv330B0Span2p114_0_3_valid
    · exact cap_adv330B0Span2p114_1_5_valid
    · exact cap_adv330B0Span2p114_1_8_valid
    · exact cap_adv330B0Span2p114_0_4_valid
    · exact cap_adv330B0Span2p114_2_10_valid
    · exact cap_adv330B0Span2p114_0_5_valid
    · exact cap_adv330B0Span2p114_0_6_valid
    · exact cap_adv330B0Span2p114_2_13_valid
    · exact cap_adv330B0Span2p114_1_6_valid
    · exact cap_adv330B0Span2p114_2_15_valid
    · exact cap_adv330B0Span2p114_2_16_valid
    · exact cap_adv330B0Span2p114_2_17_valid
    · exact cap_adv330B0Span2p114_2_18_valid
  have hExtra : model_adv330B0Span2p114_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p114_2.extra.bound := by
    simp only [model_adv330B0Span2p114_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p114_2.signs i (model_adv330B0Span2p114_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p114_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p114_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p114_2 valid_adv330B0Span2p114_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p114_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p114_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p114_2 p ha hb X h

#print axioms solution
