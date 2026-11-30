-- Prove2me | solution 1 for Hlawka330.advB0Span2p6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:20:18.062067+00:00
-- url     : https://prove2.me/submissions/efec651e-2c2c-4e5c-8ffc-3979166e99a9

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
private def cap_adv330B0Span2p6_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_0_valid : cap_adv330B0Span2p6_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p6_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_1_valid : cap_adv330B0Span2p6_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p6_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_2_valid : cap_adv330B0Span2p6_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p6_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_3_valid : cap_adv330B0Span2p6_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p6_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_4_valid : cap_adv330B0Span2p6_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p6_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_5_valid : cap_adv330B0Span2p6_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p6_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p6_0_6_valid : cap_adv330B0Span2p6_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p6_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p6_0 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 216860620256468643484649969016502043450408526116766283459920884060565012410984179993448688473810805489665534076493391857108734362966187087156418968174573490046815262580458231234132558946153259211561759563220420993817864481897698854453421985642241227211735710101797021944270352262939616739930803212507198162838802268349925865792476094030705950805083058210996735915872398463642081621368204528614661312893950103972887574687424048844312188760486601557600118235825380959681694392217346245223487071344076778537794308680305305176644176498136396993666962715950812035535585535411234913153789179387816592944274496228684451866540767555677929729682020733565855039935543109675827806214894843514736035511407513229521047431621514401012567619854069743530192051289391854976855638796927844219770621116664504662222898358278137871893702990318626763549078455433303355233125402633899215893547363265748929239022659015032124817743100399356254797606294370757865869242492715489705661891956080073133518240260803 j.val
  caps := ![cap_adv330B0Span2p6_0_0,cap_adv330B0Span2p6_0_1,cap_adv330B0Span2p6_0_2,cap_adv330B0Span2p6_0_3,cap_adv330B0Span2p6_0_4,cap_adv330B0Span2p6_0_5,cap_adv330B0Span2p6_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p6_0_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 12 10709324341338752126596799996167602307688973865534687242126658399428244534592591406453011089572877269990814610092177607281726683194895295185735987177297097588025734054830967126394831104 (-2061538158672036475053/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2663587750914331523805029388625131214526049594073438541960500202356445425214410107870460041270675174040945784873080002066909412737088738872359328813869518838099958521816094605684081880137521608991047604807265563860706713669888133200990099336634498 (-494418273339708699/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2414389673651490407101453435051839653304161858122719275728171648991279543166512047652349596210670552868019483802536239654074221612585888751213496870988022518399029649296412135337473950569710053296069966150399248761763613112430461676498569058746626 (-2053552411916229129/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2518476467306146923050733811769004812413913587199555931662593943482516412323316302317170657642150299411245455873475714464831534439900627171420746858445974682230792750414032688916517850986573745060060053593236679915175091246848723639498297554665728 (-521948794622261697/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1921889111808660627190850729408668922348588000715411674349231437998940391827358736177466178034559023768940946534737417367970212282286241999264256917478324687969798080717842011504600170077870918274263031453996146456305609575712704159655684567625858 (-2020774917521159871/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2519221409543570100865247090740969666226296178554208586934365658855458986428780493778710394909979343077477931542569427697543890096935996676685086202075776174575218094054941078423796781425590084227885852146894187102516091436546867915749998287528195 (-2087842643539482117/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1920222681232930986038002688345062881296566043097328506558848231024517834233024705021949884556591990497725400356031666348946747249670563301481409050506663630493062442491778429021276719845442749701932753680119711400611473565788616799372932715335939 (-16161486052064833269/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1907702728774190110097455250546178460546872200767512141574578979595515862032962873374085301908619959577774295005462161843029443760492245640391954952150879607001180865981139651846013472130285125660968165360308557882097044479333632409187015333150979 (-2077290494261348283/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_0_8 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1804603191959569459605534629664510022640022228186804191259403423589962677214778449920988413754981582617074463957369540341625846421177399292874039342931847036050532077154422738457805339446825550839596035771481122142803882892571966005201695515246851 (-130225123278818305563/31250000000000000000:ℚ) true)

private def tree_adv330B0Span2p6_0 : ChartTree 38 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv330B0Span2p6_0_0)
          (.leaf leaf_adv330B0Span2p6_0_1))
        (.leaf leaf_adv330B0Span2p6_0_2))
      (.split 0 true
        (.leaf leaf_adv330B0Span2p6_0_3)
        (.leaf leaf_adv330B0Span2p6_0_4)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p6_0_5)
        (.leaf leaf_adv330B0Span2p6_0_6))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p6_0_7)
        (.leaf leaf_adv330B0Span2p6_0_8)))

private theorem support_adv330B0Span2p6_0 : ∀ j, ((model_adv330B0Span2p6_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p6_0_0_valid : leaf_adv330B0Span2p6_0_0.Valid model_adv330B0Span2p6_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv330B0Span2p6_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_1_valid : leaf_adv330B0Span2p6_0_1.Valid model_adv330B0Span2p6_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p6_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_2_valid : leaf_adv330B0Span2p6_0_2.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p6_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_3_valid : leaf_adv330B0Span2p6_0_3.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p6_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_4_valid : leaf_adv330B0Span2p6_0_4.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p6_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_5_valid : leaf_adv330B0Span2p6_0_5.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) leaf_adv330B0Span2p6_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_6_valid : leaf_adv330B0Span2p6_0_6.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p6_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_7_valid : leaf_adv330B0Span2p6_0_7.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p6_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_0_8_valid : leaf_adv330B0Span2p6_0_8.Valid model_adv330B0Span2p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p6_0_8 (by decide +kernel)

private theorem valid_adv330B0Span2p6_0 : tree_adv330B0Span2p6_0.Valid model_adv330B0Span2p6_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p6_0_0_valid,leaf_adv330B0Span2p6_0_1_valid⟩,leaf_adv330B0Span2p6_0_2_valid⟩,⟨leaf_adv330B0Span2p6_0_3_valid,leaf_adv330B0Span2p6_0_4_valid⟩⟩,⟨⟨leaf_adv330B0Span2p6_0_5_valid,leaf_adv330B0Span2p6_0_6_valid⟩,⟨leaf_adv330B0Span2p6_0_7_valid,leaf_adv330B0Span2p6_0_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p6_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p6_0.orders model_adv330B0Span2p6_0.signs := by
    simpa only [model_adv330B0Span2p6_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p6_0.orders model_adv330B0Span2p6_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p6_0.orders model_adv330B0Span2p6_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p6_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p6_0_0_valid
    · exact cap_adv330B0Span2p6_0_1_valid
    · exact cap_adv330B0Span2p6_0_2_valid
    · exact cap_adv330B0Span2p6_0_3_valid
    · exact cap_adv330B0Span2p6_0_4_valid
    · exact cap_adv330B0Span2p6_0_5_valid
    · exact cap_adv330B0Span2p6_0_6_valid
  have hExtra : model_adv330B0Span2p6_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p6_0.extra.bound := by
    simp only [model_adv330B0Span2p6_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p6_0.signs i (model_adv330B0Span2p6_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p6_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p6_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p6_0 valid_adv330B0Span2p6_0
private def model_adv330B0Span2p6_1 : ChartReplay 64 37 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3355874214981736877630352667123475280137803716028942797141966595974483908135882877750963468214617959069431178219384155175280771958866619305593451321603626420996015984752892976188706008684311373830761494219242640222925092072393741154600528481589116212955205905784922892818684280310420484386588171196733277467324556441264271913647402074955583661207342192277321047446635653087980664020928317731053076961475726554507213731136060759137167665271120215024707575817605760221722695885106820562106158635310110224853683555031525261113820696320896017827879308037029059537695488273665046278372331611966772282509925183021924278671135847476673947416638575925100189637248902994343956901852243339479730772116816793681328455479051451418892998965340168615457525694898521116820536283285885153091133264565456405235472581831201043636132307602242889013139509043152920354298619823833747113141797313114893903345280342489923118614736093065584424993717794508895074696886309662695356954 j.val
  caps := ![cap_adv330B0Span2p6_0_0,cap_adv330B0Span2p6_0_4,cap_adv330B0Span2p6_0_1,cap_adv330B0Span2p6_0_2,cap_adv330B0Span2p6_0_3,cap_adv330B0Span2p6_0_5,cap_adv330B0Span2p6_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p6_1_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 12 2166302878478321924569981053571639560994935487294122473002741658995886766626730393105807501425917785878310514592357381919661166572347964550518729266413745296202253124698862770679087360 (-513122203504639010517/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2663147948478006372813927685310738163649346561860480530200648661862852675974399943764294513779032537573611586952692254961995930082671132470884512776870935129101179026050436498523013342551012411823586912185454875511817626345186665202534651486789762 (-4943896303423209/1250000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2428884400259619904644923973647856019790959593299203494033973367708768412432836603590641103570988970820267626638093025101136482912855984291493885072043334484428540061342650020202810172003766995884447028752324259664394062631695674543272155869774083 (-2054401126013157987/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2523807753220685151936350939124642439207219316856722374748861551565397306789537410892061995144814969825996154629379641108153242090355915560168650496596115457733062306380145404072431918986801462239925769013797907581094382297389232856877448650981632 (-16703308604029454517/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1930685394957541320535408261328639453769455711367730065653381910222934570904170205076333899576509245568918968407711809231636114073805229831037461328044471175721370751816927372178987638980000102082364685245788564984516290507615679433000553186439298 (-8083543228803195543/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2521717877681536403023802796696231041936285110335447204462753028022815773385886379833280166796486658488383391928014976805621144300434418848777740531790851088812512448562807374515079001480517424831483169250911825162372025658342458769186616064241924 (-41757538540461639/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1852616620587492687591006122196474208637555037414946286318214557740637336736776812437695052223557694659171648925517495084451118770325114669348544144636549877810419651026816610724894766637653353117068938043355112573247305964648989675380783115366660 (-3234874986056177883/800000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1957360838790140841137991870540384661202958203043645115972501715765537791197998153504825719199068332398382744196010346463182856261091375308128315736946888139731090728749163739021992723792981154019418867936074671655849672711329240004288623281340676 (-2072666037171995733/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p6_1_8 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1801463599038938546818273360452334777843436468823363740187812414877765888711708072561687555790668238812943085140323122206291880130043690604532179060072759802082539518074437746520353987033797285116544315708400336128201817251157162470329427729481988 (-104071620156639812061/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p6_1 : ChartTree 37 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv330B0Span2p6_1_0)
          (.leaf leaf_adv330B0Span2p6_1_1))
        (.leaf leaf_adv330B0Span2p6_1_2))
      (.split 0 true
        (.leaf leaf_adv330B0Span2p6_1_3)
        (.leaf leaf_adv330B0Span2p6_1_4)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p6_1_5)
        (.leaf leaf_adv330B0Span2p6_1_6))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p6_1_7)
        (.leaf leaf_adv330B0Span2p6_1_8)))

private theorem support_adv330B0Span2p6_1 : ∀ j, ((model_adv330B0Span2p6_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p6_1_0_valid : leaf_adv330B0Span2p6_1_0.Valid model_adv330B0Span2p6_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv330B0Span2p6_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_1_valid : leaf_adv330B0Span2p6_1_1.Valid model_adv330B0Span2p6_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p6_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_2_valid : leaf_adv330B0Span2p6_1_2.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p6_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_3_valid : leaf_adv330B0Span2p6_1_3.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p6_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_4_valid : leaf_adv330B0Span2p6_1_4.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p6_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_5_valid : leaf_adv330B0Span2p6_1_5.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false) leaf_adv330B0Span2p6_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_6_valid : leaf_adv330B0Span2p6_1_6.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p6_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_7_valid : leaf_adv330B0Span2p6_1_7.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p6_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p6_1_8_valid : leaf_adv330B0Span2p6_1_8.Valid model_adv330B0Span2p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p6_1_8 (by decide +kernel)

private theorem valid_adv330B0Span2p6_1 : tree_adv330B0Span2p6_1.Valid model_adv330B0Span2p6_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p6_1_0_valid,leaf_adv330B0Span2p6_1_1_valid⟩,leaf_adv330B0Span2p6_1_2_valid⟩,⟨leaf_adv330B0Span2p6_1_3_valid,leaf_adv330B0Span2p6_1_4_valid⟩⟩,⟨⟨leaf_adv330B0Span2p6_1_5_valid,leaf_adv330B0Span2p6_1_6_valid⟩,⟨leaf_adv330B0Span2p6_1_7_valid,leaf_adv330B0Span2p6_1_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p6_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p6_1.orders model_adv330B0Span2p6_1.signs := by
    simpa only [model_adv330B0Span2p6_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p6_1.orders model_adv330B0Span2p6_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p6_1.orders model_adv330B0Span2p6_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p6_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p6_0_0_valid
    · exact cap_adv330B0Span2p6_0_4_valid
    · exact cap_adv330B0Span2p6_0_1_valid
    · exact cap_adv330B0Span2p6_0_2_valid
    · exact cap_adv330B0Span2p6_0_3_valid
    · exact cap_adv330B0Span2p6_0_5_valid
    · exact cap_adv330B0Span2p6_0_6_valid
  have hExtra : model_adv330B0Span2p6_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p6_1.extra.bound := by
    simp only [model_adv330B0Span2p6_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p6_1.signs i (model_adv330B0Span2p6_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p6_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p6_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p6_1 valid_adv330B0Span2p6_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p6_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p6_1 p ha hb X h

#print axioms solution
