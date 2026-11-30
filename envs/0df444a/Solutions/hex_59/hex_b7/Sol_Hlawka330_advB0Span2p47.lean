-- Prove2me | solution 1 for Hlawka330.advB0Span2p47
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:14:52.529131+00:00
-- url     : https://prove2.me/submissions/209c3468-e683-41aa-82b0-67505e1569fe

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
private def cap_adv330B0Span2p47_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_0_valid : cap_adv330B0Span2p47_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_1_valid : cap_adv330B0Span2p47_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_2_valid : cap_adv330B0Span2p47_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_3_valid : cap_adv330B0Span2p47_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_4_valid : cap_adv330B0Span2p47_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_5_valid : cap_adv330B0Span2p47_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_6_valid : cap_adv330B0Span2p47_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_7_valid : cap_adv330B0Span2p47_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p47_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p47_0_8_valid : cap_adv330B0Span2p47_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p47_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p47_0 : ChartReplay 64 22 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 255896144898393326698779398021901541717647508346819964878833143125792038611338708710853498793185719894354102003212692446965956392867966867980807591221537774908715927738294850944954708969191926403690443269520790072256247341490507709905438575440246289141234976673556002240107294948722815506954136832180293811965048543803976119551317209978294999628839881055449939658082941056245605718429026098340676808038947910708151390877078537741524289792092652018340826316096250649755786808427921708494923994645871529102320040290796419932830796817610078129810165048804659042874055528589 j.val
  caps := ![cap_adv330B0Span2p47_0_0,cap_adv330B0Span2p47_0_1,cap_adv330B0Span2p47_0_2,cap_adv330B0Span2p47_0_3,cap_adv330B0Span2p47_0_4,cap_adv330B0Span2p47_0_5,cap_adv330B0Span2p47_0_6,cap_adv330B0Span2p47_0_7,cap_adv330B0Span2p47_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p47_0_0 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 308839794466206994518529890656294728663372152412127068203269940796030976978403937373202068740762949587574679001261289940534164809120373618864586028176382396158080236711824946857290039475068010835363078781040502575714430413747067838603217103700224 (-8062934643959565033/1953125000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_1 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 1475802150021558798809449364267156116231356948879257165324236947963228817399557676336477221935048928376598232962249579188858386717158977723675214552464560611125852655200694772566844578518855338095132847787301574447575739640931316211673423856050306 (-1972307839459396964991/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_2 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 633391097221307606875017468892837900547682373899944207625845040788226101370174144011673359621852201359674418099847903304686790773345656036205807636769165899092086193731846343294471868814532485991572191824331929489216379123634913801580144330940675 (-25922488326093417873/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_3 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 1398844928448083866198045941990015643114137991008529136741673524204382230230609791429801914298775693616845966174069927124372670026983857941158944348610811482082038203269216504995464887924811267155318221812121280069385765015728969827690832302862464 (-522487521326799790443/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_4 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 617414117889225113855903836823179434481691274212710698343591545124701676050675615293094149764376122934861694493413250555450600759022178524466829940949650073841896569881971474538310523416973614002776286661669294720429909400691296695310669283918086 (-2046598941368649871101/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_5 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 771323794447732364085366574046346700753711421922432415557803816445519728818651426548795343707484920923413682219033161429852022447120968340999436902459845272083909220563804970370813858692160236423544258679648899019053458535695302843151564919980162 (-2093223328608347419893/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_6 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 2138746928368063683169474416250399658338576130434742212565513897152464889606256078938238833191029670159880553965467766128351435475171305006460510882401970806648720028287896053816259375632961842633667093214210475827423010544504158406904522479300738 (-2001083927707838823/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_0_7 : ReplayLeaf 22 9 := (decodeReplayLeaf 16 3326306259567953241976330212623447617005550218245779917966647437186637342689459334158516172632895727786476930789578353411319425374268501634811610641841573365237561880223474259570641975824573998058637770869468634849169148361240956471315071833026817 (-1915565218687204937499/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p47_0 : ChartTree 22 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p47_0_0)
          (.leaf leaf_adv330B0Span2p47_0_1))
        (.leaf leaf_adv330B0Span2p47_0_2))
      (.leaf leaf_adv330B0Span2p47_0_3))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p47_0_4)
          (.leaf leaf_adv330B0Span2p47_0_5))
        (.leaf leaf_adv330B0Span2p47_0_6))
      (.leaf leaf_adv330B0Span2p47_0_7))

private theorem support_adv330B0Span2p47_0 : ∀ j, ((model_adv330B0Span2p47_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p47_0_0_valid : leaf_adv330B0Span2p47_0_0.Valid model_adv330B0Span2p47_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p47_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_1_valid : leaf_adv330B0Span2p47_0_1.Valid model_adv330B0Span2p47_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p47_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_2_valid : leaf_adv330B0Span2p47_0_2.Valid model_adv330B0Span2p47_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p47_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_3_valid : leaf_adv330B0Span2p47_0_3.Valid model_adv330B0Span2p47_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p47_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_4_valid : leaf_adv330B0Span2p47_0_4.Valid model_adv330B0Span2p47_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p47_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_5_valid : leaf_adv330B0Span2p47_0_5.Valid model_adv330B0Span2p47_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p47_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_6_valid : leaf_adv330B0Span2p47_0_6.Valid model_adv330B0Span2p47_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p47_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_0_7_valid : leaf_adv330B0Span2p47_0_7.Valid model_adv330B0Span2p47_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p47_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p47_0 : tree_adv330B0Span2p47_0.Valid model_adv330B0Span2p47_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p47_0_0_valid,leaf_adv330B0Span2p47_0_1_valid⟩,leaf_adv330B0Span2p47_0_2_valid⟩,leaf_adv330B0Span2p47_0_3_valid⟩,⟨⟨⟨leaf_adv330B0Span2p47_0_4_valid,leaf_adv330B0Span2p47_0_5_valid⟩,leaf_adv330B0Span2p47_0_6_valid⟩,leaf_adv330B0Span2p47_0_7_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p47_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p47_0.orders model_adv330B0Span2p47_0.signs := by
    simpa only [model_adv330B0Span2p47_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p47_0.orders model_adv330B0Span2p47_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p47_0.orders model_adv330B0Span2p47_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p47_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p47_0_0_valid
    · exact cap_adv330B0Span2p47_0_1_valid
    · exact cap_adv330B0Span2p47_0_2_valid
    · exact cap_adv330B0Span2p47_0_3_valid
    · exact cap_adv330B0Span2p47_0_4_valid
    · exact cap_adv330B0Span2p47_0_5_valid
    · exact cap_adv330B0Span2p47_0_6_valid
    · exact cap_adv330B0Span2p47_0_7_valid
    · exact cap_adv330B0Span2p47_0_8_valid
  have hExtra : model_adv330B0Span2p47_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p47_0.extra.bound := by
    simp only [model_adv330B0Span2p47_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p47_0.signs i (model_adv330B0Span2p47_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p47_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p47_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p47_0 valid_adv330B0Span2p47_0
private def model_adv330B0Span2p47_1 : ChartReplay 64 40 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 809163339602702752150535005278778771730439102300972105785570323704858692953080714004773768508930142327010798795486376268447132711601063960555121010787976364731812241274385186454617894226888794224630742963598985862385020251388096472175756778598784626544084678021585981335377887066400971067787006636164822677923756713493006909061333864485727105065878141408913468581892917220955506760623728410083986309942913512271199864912432779759885506112143634133126727526061258363029558742940844565801950191758142130490048528871341982229040035991876568196312150173811684147045925799093735770155571504610397960761986191871609710129848133107484213912413167180010516933261096132473274483977435233783020974495644819790474167760417170603548673675963922898103523528588440801551150167646792681748808057508349083799714415235964929506704275152361387260693994313593353129728350674279432303261949746986137244527806603331273044736203480209960017685744516765331188727378706843956322199440836740391028855722395653907311078299453665443602843447776551904087803227588 j.val
  caps := ![cap_adv330B0Span2p47_0_0,cap_adv330B0Span2p47_0_4,cap_adv330B0Span2p47_0_6,cap_adv330B0Span2p47_0_2,cap_adv330B0Span2p47_0_3,cap_adv330B0Span2p47_0_8,cap_adv330B0Span2p47_0_1,cap_adv330B0Span2p47_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p47_1_0 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 583351842458495685470576818430119549456687040606402089528782047280311502282477896005178943783397343188463538664179165666641207718994404898353716321807945085388861268502178820609964100603961634139082950175935916792901496924188266277179876610048256 (-2058626258216004764739/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_1 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 3377201312308133952942385335696193676586111887008467859227374861483869535617192846589236767989354760465291205560311614286754986702714369974014754170069665983805895155594766728072607652564617023936328264391942392756534133917230061493831322293686402 (-208723861367283251241/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_2 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2800132980200090031749492183872225045730723513873689080298499195129581604133827465903475925909283205680649535593949596223867310417010888930309890489429080138487945945640830167243488490338221273992038258878930874476168807620286986182874733719441538 (-252748238255910139473/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_3 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 1694561679087832273497169798321883220877936867003384651160612990399571932639689670039823392071992515796636445652632726764044237570177824118313025169231808166009601710693866594627220544160101651943275135238731284860078216998028938163350166302847106 (-8384817011618741919/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_4 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2786640252995157240780393636664661859406301022842041648457682333897612923617298861704767844655841832604560324054055595644297347928968234680958055842912660806515292263247167765067164210110025450710169751609640227367926436881229940337458810443128962 (-1039210817369725096467/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_5 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 3519882313030985132040468608609085378520679165940753675138676307216569758147692106740217865981757535438531614322927899298244232232805633434227939698691832409891916113718820630819076070566990593027557011237659792610697350051357923682683648197484674 (-2027042432798832117/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_6 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2973719602692985598911690370750133142223240536056823340185081228277782536158037848331040340221137769321900804537408171076520594742216570954269921384212123825433162984937986671009665650601929809116185543618458546640923943232153493818255854427598978 (-128301747060770001/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p47_1_7 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 3284509243676671680209650496247356602083388207019553859522308227591458753604303848935335491778365064422802480814517198820166980747036446019433566891101829189545347790996947569963620852856204974896791831839485606227064612656408036600227923357315202 (-987669542877687243939/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p47_1 : ChartTree 40 8 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p47_1_0)
            (.leaf leaf_adv330B0Span2p47_1_1))
          (.leaf leaf_adv330B0Span2p47_1_2))
        (.leaf leaf_adv330B0Span2p47_1_3))
      (.leaf leaf_adv330B0Span2p47_1_4))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p47_1_5)
        (.leaf leaf_adv330B0Span2p47_1_6))
      (.leaf leaf_adv330B0Span2p47_1_7))

private theorem support_adv330B0Span2p47_1 : ∀ j, ((model_adv330B0Span2p47_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p47_1_0_valid : leaf_adv330B0Span2p47_1_0.Valid model_adv330B0Span2p47_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p47_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_1_valid : leaf_adv330B0Span2p47_1_1.Valid model_adv330B0Span2p47_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p47_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_2_valid : leaf_adv330B0Span2p47_1_2.Valid model_adv330B0Span2p47_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p47_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_3_valid : leaf_adv330B0Span2p47_1_3.Valid model_adv330B0Span2p47_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p47_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_4_valid : leaf_adv330B0Span2p47_1_4.Valid model_adv330B0Span2p47_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p47_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_5_valid : leaf_adv330B0Span2p47_1_5.Valid model_adv330B0Span2p47_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p47_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_6_valid : leaf_adv330B0Span2p47_1_6.Valid model_adv330B0Span2p47_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p47_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p47_1_7_valid : leaf_adv330B0Span2p47_1_7.Valid model_adv330B0Span2p47_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p47_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p47_1_7 (by decide +kernel)

private theorem valid_adv330B0Span2p47_1 : tree_adv330B0Span2p47_1.Valid model_adv330B0Span2p47_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p47_1_0_valid,leaf_adv330B0Span2p47_1_1_valid⟩,leaf_adv330B0Span2p47_1_2_valid⟩,leaf_adv330B0Span2p47_1_3_valid⟩,leaf_adv330B0Span2p47_1_4_valid⟩,⟨⟨leaf_adv330B0Span2p47_1_5_valid,leaf_adv330B0Span2p47_1_6_valid⟩,leaf_adv330B0Span2p47_1_7_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p47_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p47_1.orders model_adv330B0Span2p47_1.signs := by
    simpa only [model_adv330B0Span2p47_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p47_1.orders model_adv330B0Span2p47_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p47_1.orders model_adv330B0Span2p47_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p47_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p47_0_0_valid
    · exact cap_adv330B0Span2p47_0_4_valid
    · exact cap_adv330B0Span2p47_0_6_valid
    · exact cap_adv330B0Span2p47_0_2_valid
    · exact cap_adv330B0Span2p47_0_3_valid
    · exact cap_adv330B0Span2p47_0_8_valid
    · exact cap_adv330B0Span2p47_0_1_valid
    · exact cap_adv330B0Span2p47_0_5_valid
  have hExtra : model_adv330B0Span2p47_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p47_1.extra.bound := by
    simp only [model_adv330B0Span2p47_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p47_1.signs i (model_adv330B0Span2p47_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p47_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p47_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p47_1 valid_adv330B0Span2p47_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p47_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p47_1 p ha hb X h

#print axioms solution
