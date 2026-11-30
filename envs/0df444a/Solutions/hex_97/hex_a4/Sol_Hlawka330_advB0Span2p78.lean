-- Prove2me | solution 1 for Hlawka330.advB0Span2p78
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:28:31.069216+00:00
-- url     : https://prove2.me/submissions/fb245127-263b-45fa-ad1c-518a56f0400d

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
private def cap_adv330B0Span2p78_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_0_valid : cap_adv330B0Span2p78_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_1_valid : cap_adv330B0Span2p78_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_2_valid : cap_adv330B0Span2p78_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_3_valid : cap_adv330B0Span2p78_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_4_valid : cap_adv330B0Span2p78_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_5_valid : cap_adv330B0Span2p78_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_6_valid : cap_adv330B0Span2p78_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_7_valid : cap_adv330B0Span2p78_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p78_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p78_0_8_valid : cap_adv330B0Span2p78_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p78_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p78_0 : ChartReplay 64 56 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2127652176652600066475944869541440221561521083248825982554384304916332397418786489795204404360373551245060816313597022490097134252170104787286259708190669615356559087442247526948815093760118511643520082342740906193034604191246919752173987456169601241419240170077462652353070218142753713047275903940041150694404387002780725450971702338254128794936567241104219700480974285772140565302759398718105853824385029314577666898454259249476569062052775876548319952553907363858278134897419982039891538692605951601173927264726636250431712423303352356546962242302278572072648627897570341592471605413564130723033469985228991106075753108146395121900229661654588643570349335247335590365399843271218332705180790110216478191115985035503000048443024998560960146884746058951142237827789309229000190458912868632988695834709510553085846711488816850276654294250874781169411645237025046334819344306370797281746026088039331256901996889897612360206573745780706217238567107604224791554207123977247114679072663824870465970412714712433814132462522200955351272674432929385716965267650349465680693332593358163359903588900774546895966987500473226810393026496992436482258305489054592650281755886490106702944326935991908661989396023274570474552559739161957083524197701204694101976015742501016637883879097159152864950371874401399687148329601391788142345195988423998416177073740612762747092114231171463086054009437067499155147552356833100089154140278170517891483330901020637578820386529 j.val
  caps := ![cap_adv330B0Span2p78_0_0,cap_adv330B0Span2p78_0_1,cap_adv330B0Span2p78_0_2,cap_adv330B0Span2p78_0_3,cap_adv330B0Span2p78_0_4,cap_adv330B0Span2p78_0_5,cap_adv330B0Span2p78_0_6,cap_adv330B0Span2p78_0_7,cap_adv330B0Span2p78_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p78_0_0 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 607106096890071530285476538066409572984485517029170796145786709034509380352100166656548535664197377065901450529535512057991265190867999507745463277897504066016969457286010575218564905293473364099973115946434551568617061382029368574637185387626752 (-2068906764996876406521/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_1 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 758917823360702375097201961541492442783578978225928644706593842013007707697509214005861188442417893506157599511702566348040767276591073010475634657033447254811244319525921219078481815724438484622012535441177942008533725772480111723210365474136321 (-1045205308196739975159/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_2 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 710571697278283703233170568444029773155669060015458289895939455864348155959693406780857046273778295782355563651222508209767559399326381433848158639768455958944037060296723555305126659381039345871887502918602136855578865410586898942195812075335937 (-418926387352081885773/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_3 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2871429265895500314637272867286112341569480693111795337077335982927479635676611547792151084897944942479409618184003729490511846779170013153916200857201002876916601890839162814089873264470411978684436429852266062580269425078621285783946231209021570 (-51981914935222636239/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_4 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3018712342642019314151436680402604013315073440727604291141407182553915890290981355628982396094160827321554796569180228584315470960750507867236272326158122700148173659120827596397670575743492290785409720798245978617781058370608968547129303281860738 (-1016988658467773421/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_5 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2387521612761348491427074100020584538033517839233593059092322173536090845609342151095624408302167464238780611754190011910081590180473077289097562213913862358740233464958760453327530846569333640337916700662339168251197068000686255016304218391064706 (-413160130878443253939/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_6 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3641174797911638666508364695609833028248373960858009464887244002241502266209592721937028973734216311586254069959490596979526960183388148033896703504371197658019011482186397978982103382833285135003483484184908836383575011110533045904750258380734594 (-2096892840488805717/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_7 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2070364304510507662145150973042520845644074340642346426843715331924768779486752826631196654292806662994404286332091588796875718109205695486248923068697683892906857568201717556720330736898914060748967703967633978260664818188593615408304283104673921 (-411405191395774984737/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_8 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 1635563399948887485921273404212865260357794478760853559125931202341609511740937844411480008070116218333788286603585310583814817197805841886551036775200939854812973157171351280380258047293389473576517512052016969357078201408562676933521919407456517 (-51501167150381963277/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_9 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 1564706109234929598310441048464830498421274086199427861690061650097542033701166019914260296339500810136379249355031891273524200192677107805444714473171878890961817583150923714654402650932325532411631515367458038664757582893033363704360750024523905 (-2061809407877036098389/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_10 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 916790800997752291061766741624799319137184354488739567953060999707501528408104726863371520643639723689825155396029092433891259428454436065604942965315292583679316356833794068507036585834430196825709970462161217213943228207275313155924393178317061 (-1046942405123407069197/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_11 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 3329794490665084733950088680210821000150738092343934288036666656005654127386998395270977038389152109709523418440666042829311385712123539204140964963983767224034022783473797234486550674790447251171432026090565745044592128708600942481751143069757570 (-191757402708038243421/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_0_12 : ReplayLeaf 56 9 := (decodeReplayLeaf 16 2946009574746035994620272879366219499415488199678614846345444000578404547013717442945524042223871833926796851509287094268779873745039756216813402140365408928811598378532845746658300097491028122934479037284146622097009288314049026381351333147349121 (-908975088197640813633/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p78_0 : ChartTree 56 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p78_0_0)
          (.split 2 false
            (.leaf leaf_adv330B0Span2p78_0_1)
            (.leaf leaf_adv330B0Span2p78_0_2)))
        (.split 2 false
          (.leaf leaf_adv330B0Span2p78_0_3)
          (.split 2 true
            (.leaf leaf_adv330B0Span2p78_0_4)
            (.leaf leaf_adv330B0Span2p78_0_5))))
      (.leaf leaf_adv330B0Span2p78_0_6))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p78_0_7)
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv330B0Span2p78_0_8)
          (.split 2 true
            (.leaf leaf_adv330B0Span2p78_0_9)
            (.split 1 false
              (.leaf leaf_adv330B0Span2p78_0_10)
              (.leaf leaf_adv330B0Span2p78_0_11))))
        (.leaf leaf_adv330B0Span2p78_0_12)))

private theorem support_adv330B0Span2p78_0 : ∀ j, ((model_adv330B0Span2p78_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p78_0_0_valid : leaf_adv330B0Span2p78_0_0.Valid model_adv330B0Span2p78_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p78_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_1_valid : leaf_adv330B0Span2p78_0_1.Valid model_adv330B0Span2p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p78_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_2_valid : leaf_adv330B0Span2p78_0_2.Valid model_adv330B0Span2p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p78_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_3_valid : leaf_adv330B0Span2p78_0_3.Valid model_adv330B0Span2p78_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span2p78_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_4_valid : leaf_adv330B0Span2p78_0_4.Valid model_adv330B0Span2p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p78_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_5_valid : leaf_adv330B0Span2p78_0_5.Valid model_adv330B0Span2p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p78_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_6_valid : leaf_adv330B0Span2p78_0_6.Valid model_adv330B0Span2p78_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p78_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_7_valid : leaf_adv330B0Span2p78_0_7.Valid model_adv330B0Span2p78_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p78_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_8_valid : leaf_adv330B0Span2p78_0_8.Valid model_adv330B0Span2p78_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_adv330B0Span2p78_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_9_valid : leaf_adv330B0Span2p78_0_9.Valid model_adv330B0Span2p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p78_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_10_valid : leaf_adv330B0Span2p78_0_10.Valid model_adv330B0Span2p78_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv330B0Span2p78_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_11_valid : leaf_adv330B0Span2p78_0_11.Valid model_adv330B0Span2p78_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_adv330B0Span2p78_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_0_12_valid : leaf_adv330B0Span2p78_0_12.Valid model_adv330B0Span2p78_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p78_0_12 (by decide +kernel)

private theorem valid_adv330B0Span2p78_0 : tree_adv330B0Span2p78_0.Valid model_adv330B0Span2p78_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p78_0_0_valid,⟨leaf_adv330B0Span2p78_0_1_valid,leaf_adv330B0Span2p78_0_2_valid⟩⟩,⟨leaf_adv330B0Span2p78_0_3_valid,⟨leaf_adv330B0Span2p78_0_4_valid,leaf_adv330B0Span2p78_0_5_valid⟩⟩⟩,leaf_adv330B0Span2p78_0_6_valid⟩,⟨leaf_adv330B0Span2p78_0_7_valid,⟨⟨leaf_adv330B0Span2p78_0_8_valid,⟨leaf_adv330B0Span2p78_0_9_valid,⟨leaf_adv330B0Span2p78_0_10_valid,leaf_adv330B0Span2p78_0_11_valid⟩⟩⟩,leaf_adv330B0Span2p78_0_12_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p78_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p78_0.orders model_adv330B0Span2p78_0.signs := by
    simpa only [model_adv330B0Span2p78_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p78_0.orders model_adv330B0Span2p78_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p78_0.orders model_adv330B0Span2p78_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p78_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p78_0_0_valid
    · exact cap_adv330B0Span2p78_0_1_valid
    · exact cap_adv330B0Span2p78_0_2_valid
    · exact cap_adv330B0Span2p78_0_3_valid
    · exact cap_adv330B0Span2p78_0_4_valid
    · exact cap_adv330B0Span2p78_0_5_valid
    · exact cap_adv330B0Span2p78_0_6_valid
    · exact cap_adv330B0Span2p78_0_7_valid
    · exact cap_adv330B0Span2p78_0_8_valid
  have hExtra : model_adv330B0Span2p78_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p78_0.extra.bound := by
    simp only [model_adv330B0Span2p78_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p78_0.signs i (model_adv330B0Span2p78_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p78_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p78_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p78_0 valid_adv330B0Span2p78_0
private def model_adv330B0Span2p78_1 : ChartReplay 64 13 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1108825104547054659764790766145185118418210509638168346044734079387790325222523350029835543147875161834111085953737417616237659394299551308802574283917204323588006166388103689909136186131825291073203970997604251687890437025487796733439192949650184315438024623808236428576014597978793657055172805031234522267329107435913298927101159612444 j.val
  caps := ![cap_adv330B0Span2p78_0_0,cap_adv330B0Span2p78_0_2,cap_adv330B0Span2p78_0_1,cap_adv330B0Span2p78_0_8,cap_adv330B0Span2p78_0_4,cap_adv330B0Span2p78_0_3,cap_adv330B0Span2p78_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p78_1_0 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 2937606235603931334741925853279936604366401205733467576527368353600797229188162040735730013146505993902279801463011892554952159759352717777337520356174131245977453461564449395912182928083689389068766156907177390440585051582061683611121581472477314 (-2076666758620965317277/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_1_1 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3449557447641333647328136949633018833374075180199952839439572126992208045143525089731374227377580507688426768128816576140347649223010353616319703350747793229351526843357704268254594603456773381185982964195686321101931293070772579649750238040096896 (-198654355560879909963/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_1_2 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3468030869064450304963634424779590103058252123724196611341924262796836559039274444485904080060071624059760155698553121877785904414190746387845251566253220830959638464558772026104965076356342641661983418464801765754190857393104426666897277815455874 (-1997182053702895233/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_1_3 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3383477033907523511015058927355534043729447722589629045842220734257458283038205805342573654733402826839350279323633162767353345893683151712345859123176071072371025679346975538579216222571094852993856459205378507235838098606926287152797383516250242 (-1948488910667814429/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p78_1 : ChartTree 13 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv330B0Span2p78_1_0)
        (.leaf leaf_adv330B0Span2p78_1_1))
      (.leaf leaf_adv330B0Span2p78_1_2))
    (.leaf leaf_adv330B0Span2p78_1_3)

private theorem support_adv330B0Span2p78_1 : ∀ j, ((model_adv330B0Span2p78_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p78_1_0_valid : leaf_adv330B0Span2p78_1_0.Valid model_adv330B0Span2p78_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p78_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_1_1_valid : leaf_adv330B0Span2p78_1_1.Valid model_adv330B0Span2p78_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p78_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_1_2_valid : leaf_adv330B0Span2p78_1_2.Valid model_adv330B0Span2p78_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p78_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_1_3_valid : leaf_adv330B0Span2p78_1_3.Valid model_adv330B0Span2p78_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p78_1_3 (by decide +kernel)

private theorem valid_adv330B0Span2p78_1 : tree_adv330B0Span2p78_1.Valid model_adv330B0Span2p78_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p78_1_0_valid,leaf_adv330B0Span2p78_1_1_valid⟩,leaf_adv330B0Span2p78_1_2_valid⟩,leaf_adv330B0Span2p78_1_3_valid⟩

theorem middlePrimal_replay_adv330B0Span2p78_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p78_1.orders model_adv330B0Span2p78_1.signs := by
    simpa only [model_adv330B0Span2p78_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p78_1.orders model_adv330B0Span2p78_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p78_1.orders model_adv330B0Span2p78_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p78_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p78_0_0_valid
    · exact cap_adv330B0Span2p78_0_2_valid
    · exact cap_adv330B0Span2p78_0_1_valid
    · exact cap_adv330B0Span2p78_0_8_valid
    · exact cap_adv330B0Span2p78_0_4_valid
    · exact cap_adv330B0Span2p78_0_3_valid
    · exact cap_adv330B0Span2p78_0_6_valid
  have hExtra : model_adv330B0Span2p78_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p78_1.extra.bound := by
    simp only [model_adv330B0Span2p78_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p78_1.signs i (model_adv330B0Span2p78_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p78_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p78_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p78_1 valid_adv330B0Span2p78_1
private def model_adv330B0Span2p78_2 : ChartReplay 64 13 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1108825104547054659764790766145185118418210509638168346044734079387790325222523350029835543147875161834111085953737417616237659394299551308802574283917204323588006166388103689909136186131825291073203970997604251687890437025487796733439192949650184315438024623808236428576014597978793657055172805031234522267329107435913298927101159612444 j.val
  caps := ![cap_adv330B0Span2p78_0_0,cap_adv330B0Span2p78_0_2,cap_adv330B0Span2p78_0_1,cap_adv330B0Span2p78_0_4,cap_adv330B0Span2p78_0_3,cap_adv330B0Span2p78_0_6,cap_adv330B0Span2p78_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p78_2_0 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 2937606235603931334741925853279936604366401205733467576527368353600797229188163093051602368552443133320699443698836808134120051693208674051654616798592996734807283987705515947408208748006863479546061112536835390379619107834704656832559910807531650 (-2076666760196128399383/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_2_1 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3449557447641333647328183218277718308806976768666045603025750222731467141596634988821900983506351709769659447837513391450105692813816737861943920358872819704028425851466071968790887951336078854410314752263320926464565061286497316605678217205317760 (-248317944144064740129/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_2_2 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3468030869064450304963628641199002668627534159082698818458573939131174394609579690548101742955573654218642674692309103440999117400119540437367014970095043398348608811903693435870224644976209266606554001459097296689360934161002098720927660581945474 (-1997182059893440671/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p78_2_3 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3383477033907523511015058927355534043729447722589629045842220734257458283038205805342573654733402826839350279323633162767353345893683151712345859123176071072371025679346975538579216222571094852993856733233735335466551500969479506615205861977776258 (-974244454962690531/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p78_2 : ChartTree 13 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv330B0Span2p78_2_0)
        (.leaf leaf_adv330B0Span2p78_2_1))
      (.leaf leaf_adv330B0Span2p78_2_2))
    (.leaf leaf_adv330B0Span2p78_2_3)

private theorem support_adv330B0Span2p78_2 : ∀ j, ((model_adv330B0Span2p78_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p78_2_0_valid : leaf_adv330B0Span2p78_2_0.Valid model_adv330B0Span2p78_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p78_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_2_1_valid : leaf_adv330B0Span2p78_2_1.Valid model_adv330B0Span2p78_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p78_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_2_2_valid : leaf_adv330B0Span2p78_2_2.Valid model_adv330B0Span2p78_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p78_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p78_2_3_valid : leaf_adv330B0Span2p78_2_3.Valid model_adv330B0Span2p78_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p78_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p78_2_3 (by decide +kernel)

private theorem valid_adv330B0Span2p78_2 : tree_adv330B0Span2p78_2.Valid model_adv330B0Span2p78_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p78_2_0_valid,leaf_adv330B0Span2p78_2_1_valid⟩,leaf_adv330B0Span2p78_2_2_valid⟩,leaf_adv330B0Span2p78_2_3_valid⟩

theorem middlePrimal_replay_adv330B0Span2p78_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p78_2.orders model_adv330B0Span2p78_2.signs := by
    simpa only [model_adv330B0Span2p78_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p78_2.orders model_adv330B0Span2p78_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p78_2.orders model_adv330B0Span2p78_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p78_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p78_0_0_valid
    · exact cap_adv330B0Span2p78_0_2_valid
    · exact cap_adv330B0Span2p78_0_1_valid
    · exact cap_adv330B0Span2p78_0_4_valid
    · exact cap_adv330B0Span2p78_0_3_valid
    · exact cap_adv330B0Span2p78_0_6_valid
    · exact cap_adv330B0Span2p78_0_8_valid
  have hExtra : model_adv330B0Span2p78_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p78_2.extra.bound := by
    simp only [model_adv330B0Span2p78_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p78_2.signs i (model_adv330B0Span2p78_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p78_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p78_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p78_2 valid_adv330B0Span2p78_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p78_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p78_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p78_2 p ha hb X h

#print axioms solution
