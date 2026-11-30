-- Prove2me | solution 1 for Hlawka330.advB0Span2p91
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:32:59.382159+00:00
-- url     : https://prove2.me/submissions/2004198f-e494-4f57-8bae-d712743cd909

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
private def cap_adv330B0Span2p91_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_0_0_valid : cap_adv330B0Span2p91_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p91_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_0_1_valid : cap_adv330B0Span2p91_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p91_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_0_2_valid : cap_adv330B0Span2p91_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p91_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_0_3_valid : cap_adv330B0Span2p91_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p91_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_0_4_valid : cap_adv330B0Span2p91_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p91_0 : ChartReplay 64 58 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 16190822272748073905918875053948297756848590448001638668862080430228225622647139797343019515604221425201316134087297598529161031609233623318439865479307671912258080763194703156849126545381680937928431298931345905749290503327199419562926249468092218952900029552340996276099368018538519529642524068043483933425073492056291115758775793228112113891455587041966679086618207178923459805253964010862939954916652716910710449669854171621931818715691052958523801236062834894134634364796276506947389430487911421730349616933068191006710865412415955666214490524271775444052929379977939627420850129880118110283612967663606134341765626440950098574239643963058109653066400886504223766956734256354410963762832914492078684435294505984778079705488520328987746683691921443031293978398367443480166777347774711397952656448812029501274435228959213579961210556351806459071522706556334095524825626398462253064415680543335115083196586689141585983820486073262909672608503195089841539956117065138442177596264343428575601265071475961023749870719500641258135126256550207648781300222251166452498481656628308877638731986218401067304975608946673717283987366335883524553696687779441527622510177429393109311853050790815403099465821531294727254599462419982234669681102184312667429565331846413325125538909761782318522687002421734671054939777683967490735968516588915656002523157806963265641763441444690052751768675292688317387780171463837690360825301541547323458035297921547520419177089444435742352710730350495927983109543043347146563630438 j.val
  caps := ![cap_adv330B0Span2p91_0_0,cap_adv330B0Span2p91_0_1,cap_adv330B0Span2p91_0_2,cap_adv330B0Span2p91_0_3,cap_adv330B0Span2p91_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p91_0_0 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 553114819370004417096960153385544223548330868692714908433963376407806573387313675273046358308761477558053240832547687343944373316953871936437086286075206378280784017527999213272646009699352781996463072563742814723361315638559507442109200692576512 (-1031830566373571469/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_1 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 2710563573983861895437028002029206583517524123461037282844400694322867857628926904072759291240799147921887637170501176682512937862605763556759784737756579492504691774672091808382757890488625493852344257642855058856489380336821561754578889061265538 (-1044581123596107683583/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_2 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 1701658946949828709913245103203958354106587810330878363550058170911776924368663477384621627842464010517251266091532640356862832299949044343504362198322685353501822463046367375635598082594102927378686468789659238464905220477900492820803494140616834 (-1034738888836446712167/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_3 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 2364159937679508827769420217082187646001094831314582312538391456823183729165968028950421519615236142285004576681159291617574528923643939985242079521860351836712453694848915003464921216059577433231003727723570744910296612832640922149490219843506306 (-2073358124328373394493/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_4 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 2234121544415260327816329224655559455432348197983647994754015354977064832771469166679705715426333564450438537068377461881853562464293745013567842651875698118259796317303646259755026032040974158642121492333097959800789188916529439181467232536825986 (-41478329735517687471/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_5 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 3451212756177364177129172992948370197277758477136387807061678302429968772744733658139088416200419124306153547960086586539389305442276570594833689245305257611265419644846393775118048362121193428563295461543522500439807690436447103737328852173684866 (-496874200636704573/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_6 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 2706705841118195813749595148474456532940052586661311936370055908100428518630231292103464806841373007793330234455755957831145841108031399521638874176322295661651291264538369058425638071335949232769214931732338222881171834405570541625388770326532226 (-410820955634110953/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_7 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 1873974453144526007771228501156926981553366589287436434229577355499654092824574267404736696869095004572875994927663724824088318950676348446720421036570126207713242014474953788695155463764633477516700562208748199231458870578199821854785639041405058 (-2090141239649188131123/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_8 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 2574500655726438724104827731080285352537149410475267500343293727623591511604288102634674811380137458611988170987591337552237755141247657985752791850631045494161925571996280268592148539551944117271490842686658875179295067102432375991039099671494786 (-2024803095740400019737/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_9 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 3500902956012773621652797663505350088877242446045753999501095458880964441816156160580978230171267511332390365723314783553988186727182162501207991675501672820156695054080193615060162243541782603421735353901227474775485327616729216076124913555239042 (-315017591543159157/78125000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_10 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 2751584000616095325882593053360164435628748332733312231424973549999947580764263720487428638954491720461500746113158065943259344568868306909136905621952380218457218036977883854089129250278672114411111752347993778068709915098407103855783301724930307 (-1022074409310402327/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_0_11 : ReplayLeaf 58 5 := (decodeReplayLeaf 16 3335732253329838892756725181865457609021612370350177024384943186971637787738602658611562210592272889011835239379189546517011395937162094490268659940045968932686332533081109239850733899545484507675462527009912527653788384988207271707989825281925250 (-1920993477354487221/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p91_0 : ChartTree 58 5 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_adv330B0Span2p91_0_0)
            (.leaf leaf_adv330B0Span2p91_0_1))
          (.split 2 false
            (.leaf leaf_adv330B0Span2p91_0_2)
            (.leaf leaf_adv330B0Span2p91_0_3)))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p91_0_4)
          (.split 2 false
            (.leaf leaf_adv330B0Span2p91_0_5)
            (.leaf leaf_adv330B0Span2p91_0_6))))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p91_0_7)
        (.leaf leaf_adv330B0Span2p91_0_8)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p91_0_9)
        (.leaf leaf_adv330B0Span2p91_0_10))
      (.leaf leaf_adv330B0Span2p91_0_11))

private theorem support_adv330B0Span2p91_0 : ∀ j, ((model_adv330B0Span2p91_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p91_0_0_valid : leaf_adv330B0Span2p91_0_0.Valid model_adv330B0Span2p91_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p91_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_1_valid : leaf_adv330B0Span2p91_0_1.Valid model_adv330B0Span2p91_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p91_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_2_valid : leaf_adv330B0Span2p91_0_2.Valid model_adv330B0Span2p91_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p91_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_3_valid : leaf_adv330B0Span2p91_0_3.Valid model_adv330B0Span2p91_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p91_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_4_valid : leaf_adv330B0Span2p91_0_4.Valid model_adv330B0Span2p91_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p91_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_5_valid : leaf_adv330B0Span2p91_0_5.Valid model_adv330B0Span2p91_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p91_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_6_valid : leaf_adv330B0Span2p91_0_6.Valid model_adv330B0Span2p91_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p91_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_7_valid : leaf_adv330B0Span2p91_0_7.Valid model_adv330B0Span2p91_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_adv330B0Span2p91_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_8_valid : leaf_adv330B0Span2p91_0_8.Valid model_adv330B0Span2p91_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv330B0Span2p91_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_9_valid : leaf_adv330B0Span2p91_0_9.Valid model_adv330B0Span2p91_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p91_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_10_valid : leaf_adv330B0Span2p91_0_10.Valid model_adv330B0Span2p91_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p91_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_0_11_valid : leaf_adv330B0Span2p91_0_11.Valid model_adv330B0Span2p91_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p91_0_11 (by decide +kernel)

private theorem valid_adv330B0Span2p91_0 : tree_adv330B0Span2p91_0.Valid model_adv330B0Span2p91_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p91_0_0_valid,leaf_adv330B0Span2p91_0_1_valid⟩,⟨leaf_adv330B0Span2p91_0_2_valid,leaf_adv330B0Span2p91_0_3_valid⟩⟩,⟨leaf_adv330B0Span2p91_0_4_valid,⟨leaf_adv330B0Span2p91_0_5_valid,leaf_adv330B0Span2p91_0_6_valid⟩⟩⟩,⟨leaf_adv330B0Span2p91_0_7_valid,leaf_adv330B0Span2p91_0_8_valid⟩⟩,⟨⟨leaf_adv330B0Span2p91_0_9_valid,leaf_adv330B0Span2p91_0_10_valid⟩,leaf_adv330B0Span2p91_0_11_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p91_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p91_0.orders model_adv330B0Span2p91_0.signs := by
    simpa only [model_adv330B0Span2p91_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p91_0.orders model_adv330B0Span2p91_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p91_0.orders model_adv330B0Span2p91_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p91_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p91_0_0_valid
    · exact cap_adv330B0Span2p91_0_1_valid
    · exact cap_adv330B0Span2p91_0_2_valid
    · exact cap_adv330B0Span2p91_0_3_valid
    · exact cap_adv330B0Span2p91_0_4_valid
  have hExtra : model_adv330B0Span2p91_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p91_0.extra.bound := by
    simp only [model_adv330B0Span2p91_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p91_0.signs i (model_adv330B0Span2p91_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p91_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p91_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p91_0 valid_adv330B0Span2p91_0
private def model_adv330B0Span2p91_1 : ChartReplay 64 8 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 241325673463331633336522879663557105588351368425425518649529554450544280602920074717009458511350237102788087062670457009018932817853330302442533294333634464930172287426667696913464480459344700356851950780001 j.val
  caps := ![cap_adv330B0Span2p91_0_0,cap_adv330B0Span2p91_0_2,cap_adv330B0Span2p91_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p91_1_0 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 3576045201360867542373388596969507417474339148138595407483325369639399579060715648608482630230541817114502991255547394100314330219075945714258645549133934856410299653877380401958719193846866947939633336487422180530526504387088337113718245108412546 (-261105499941967166103/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_1_1 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 1156798036195192219079241873595192149999070307896364278632023529178002636256961333155664612716289797926030585562590909907169857486848909934082391253626055813025071720965548238585827820062422624639813365899515537421622069189808234764324188064399490 (-1023272613482382655089/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_1_2 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 3508631445209795195602011022345634363725357983559640420292713789510629321674661572969411227634123018069146646131722055781335950460201685850007264213658736643382846960366723801993395319437630819953634952608208477795291952505329363940450611890569474 (-1010281649510359879893/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p91_1 : ChartTree 8 3 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv330B0Span2p91_1_0)
      (.leaf leaf_adv330B0Span2p91_1_1))
    (.leaf leaf_adv330B0Span2p91_1_2)

private theorem support_adv330B0Span2p91_1 : ∀ j, ((model_adv330B0Span2p91_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p91_1_0_valid : leaf_adv330B0Span2p91_1_0.Valid model_adv330B0Span2p91_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p91_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_1_1_valid : leaf_adv330B0Span2p91_1_1.Valid model_adv330B0Span2p91_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p91_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_1_2_valid : leaf_adv330B0Span2p91_1_2.Valid model_adv330B0Span2p91_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p91_1_2 (by decide +kernel)

private theorem valid_adv330B0Span2p91_1 : tree_adv330B0Span2p91_1.Valid model_adv330B0Span2p91_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p91_1_0_valid,leaf_adv330B0Span2p91_1_1_valid⟩,leaf_adv330B0Span2p91_1_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p91_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p91_1.orders model_adv330B0Span2p91_1.signs := by
    simpa only [model_adv330B0Span2p91_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p91_1.orders model_adv330B0Span2p91_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p91_1.orders model_adv330B0Span2p91_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p91_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p91_0_0_valid
    · exact cap_adv330B0Span2p91_0_2_valid
    · exact cap_adv330B0Span2p91_0_3_valid
  have hExtra : model_adv330B0Span2p91_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p91_1.extra.bound := by
    simp only [model_adv330B0Span2p91_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p91_1.signs i (model_adv330B0Span2p91_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p91_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p91_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p91_1 valid_adv330B0Span2p91_1
private def model_adv330B0Span2p91_2 : ChartReplay 64 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1381017996974457528870733085655781452065205988512152103798472120444338846745101130699141380503335617354283843278154990842459556595128926042276195767664178865876316431935161398900034401434200505505548331376258601114642681432277503683415058237391952168713155276 j.val
  caps := ![cap_adv330B0Span2p91_0_0,cap_adv330B0Span2p91_0_4,cap_adv330B0Span2p91_0_2,cap_adv330B0Span2p91_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p91_2_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3634090657703057993339132231258334220974146963244664934667443610541291854771587952535895500452967029707915703176154710647502314726960575620251022037211335770634605964020445032047623335845794531448601157171558774709455224459406407409948348790575234 (-1048692904962239876823/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_2_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 2965860305806581872109055213175637912041345054561026898956608358053654055769238280806965347697171827252994551101019041275447333889564872449275464162522132161349100585328408736470026603639105960207937941402172978540326059250586673578794162644689026 (-2057053193608275133227/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_2_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3533215424640431076261736548706026600127613058907923622644801502541553502054715223359804082989946574111490304146539056194715052411539734781707102373353259611160643342694711799467268524293074405740400997655297078374515856422337373039551033392390403 (-1017360395201047383387/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p91_2 : ChartTree 10 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv330B0Span2p91_2_0)
      (.leaf leaf_adv330B0Span2p91_2_1))
    (.leaf leaf_adv330B0Span2p91_2_2)

private theorem support_adv330B0Span2p91_2 : ∀ j, ((model_adv330B0Span2p91_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p91_2_0_valid : leaf_adv330B0Span2p91_2_0.Valid model_adv330B0Span2p91_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p91_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_2_1_valid : leaf_adv330B0Span2p91_2_1.Valid model_adv330B0Span2p91_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p91_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_2_2_valid : leaf_adv330B0Span2p91_2_2.Valid model_adv330B0Span2p91_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p91_2_2 (by decide +kernel)

private theorem valid_adv330B0Span2p91_2 : tree_adv330B0Span2p91_2.Valid model_adv330B0Span2p91_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p91_2_0_valid,leaf_adv330B0Span2p91_2_1_valid⟩,leaf_adv330B0Span2p91_2_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p91_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p91_2.orders model_adv330B0Span2p91_2.signs := by
    simpa only [model_adv330B0Span2p91_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p91_2.orders model_adv330B0Span2p91_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p91_2.orders model_adv330B0Span2p91_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p91_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p91_0_0_valid
    · exact cap_adv330B0Span2p91_0_4_valid
    · exact cap_adv330B0Span2p91_0_2_valid
    · exact cap_adv330B0Span2p91_0_3_valid
  have hExtra : model_adv330B0Span2p91_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p91_2.extra.bound := by
    simp only [model_adv330B0Span2p91_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p91_2.signs i (model_adv330B0Span2p91_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p91_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p91_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p91_2 valid_adv330B0Span2p91_2
private def cap_adv330B0Span2p91_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_3_3_valid : cap_adv330B0Span2p91_3_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_3_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p91_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_3_4_valid : cap_adv330B0Span2p91_3_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_3_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p91_3_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p91_3_7_valid : cap_adv330B0Span2p91_3_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p91_3_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p91_3 : ChartReplay 64 41 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 164711656924998151186073783457391036007301294368554084028674945480440294382877597955175869456390342942989276771133564017907879070632061796346845523443768516365052994135569219484775038906948710310219425655481050044745876343415999938399383913021120976030454487153106180159614067344416350429924297334146764293617067984063927552897852077431193356297433429620304004415226085699035716476884719405380879174317684836898309523847453663883086431982556911314286464773965744566581748286764059687162279840526665910926337765632891697167926900755854324069702671701616392111014949208247658389515336696783859251429527646942053796318010966807258703528062623335382894041140050889311121279211135133650471696867952419443097025952509474120286004596818191500454606288618223499986103884129117881902422785983924841052290609762501159462339847637881404548739086098267664818321630616402611122166332791563947984727863225007968959069254038716568109954298393048639055918617888715200820721785609406015538550042247563635049727922607873086135529617173981248449008691228100494896508609672333567885 j.val
  caps := ![cap_adv330B0Span2p91_0_0,cap_adv330B0Span2p91_0_1,cap_adv330B0Span2p91_0_2,cap_adv330B0Span2p91_3_3,cap_adv330B0Span2p91_3_4,cap_adv330B0Span2p91_0_3,cap_adv330B0Span2p91_0_4,cap_adv330B0Span2p91_3_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p91_3_0 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 590494562215747597144739026187739190977244168902090322989000878284991020496219589565054033985082171899713168584460278572244523686903801631102970046951130138155693477222030731976646964432372985267724457650744085553234260028907969016397567822561536 (-257727849802795047/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_1 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 911592614902557418261366421174170569111627581958401156055302029997251562918196641147467164405965826021268414509292621015345155807977900625632640041627555658277216310330278554503637405435916444283457270988110847870005203288012654038480320765489282 (-1046163717907897763763/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_2 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2501615637451600350744864956000077301647007798396030998511454043480719787504487575614758443701150526788202982884731794377055994538370474542917886868391097227498153228321229921899888511431466428799341387854134077840229237782903873087582655566028930 (-101023032726256398867/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_3 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 1453935438566183656362414253280738775401590669187093351793397385170995673299433931478023541889874700774787018278253056397034011317776717492848270046584424485267757779735957786998388471013019821166720794085401029429015022304500008462336629161517186 (-16749062823846038727/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_4 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2582985678045346658406297335797896180302508331117557724185546283160723145541146779554683579711993224254194810338682756406508693866150140303578000024521383944327130552926800905922144358557078894213580807120221659695622860023229661678073418141298818 (-1040164496156862668679/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_5 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 3193962634735918763198148426918425493035781137144023432359966593719895954123308062549882489510484453864414517650160944899583873695683830484439580916398375410649328298615252585277407312134737077253712544596886485428263883107071795685193858591502466 (-254967147317301043383/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_6 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 3026029602886438262594768013629542604778555112034953035236250908116314751868290500522013448487233984158198833124823462113353219731024382829135510384808259989273616326556444275857953163743931671371902128461687708708556380535762769141355634525810818 (-513486758718125601/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p91_3_7 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 3217639998626065119251545406167032704289913077119812331816755049513234357381322881499072009632448617692220770713951667610809590220153386163822563293295246536967084628135696332488502793487082248314156824998010001670942555153880211758579478992593158 (-78755110624866273/20000000000000000:ℚ) true)

private def tree_adv330B0Span2p91_3 : ChartTree 41 8 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p91_3_0)
            (.leaf leaf_adv330B0Span2p91_3_1))
          (.leaf leaf_adv330B0Span2p91_3_2))
        (.leaf leaf_adv330B0Span2p91_3_3))
      (.leaf leaf_adv330B0Span2p91_3_4))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p91_3_5)
        (.leaf leaf_adv330B0Span2p91_3_6))
      (.leaf leaf_adv330B0Span2p91_3_7))

private theorem support_adv330B0Span2p91_3 : ∀ j, ((model_adv330B0Span2p91_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p91_3_0_valid : leaf_adv330B0Span2p91_3_0.Valid model_adv330B0Span2p91_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p91_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_1_valid : leaf_adv330B0Span2p91_3_1.Valid model_adv330B0Span2p91_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p91_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_2_valid : leaf_adv330B0Span2p91_3_2.Valid model_adv330B0Span2p91_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p91_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_3_valid : leaf_adv330B0Span2p91_3_3.Valid model_adv330B0Span2p91_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p91_3_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_4_valid : leaf_adv330B0Span2p91_3_4.Valid model_adv330B0Span2p91_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p91_3_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_5_valid : leaf_adv330B0Span2p91_3_5.Valid model_adv330B0Span2p91_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p91_3_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_6_valid : leaf_adv330B0Span2p91_3_6.Valid model_adv330B0Span2p91_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p91_3_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p91_3_7_valid : leaf_adv330B0Span2p91_3_7.Valid model_adv330B0Span2p91_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p91_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p91_3_7 (by decide +kernel)

private theorem valid_adv330B0Span2p91_3 : tree_adv330B0Span2p91_3.Valid model_adv330B0Span2p91_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p91_3_0_valid,leaf_adv330B0Span2p91_3_1_valid⟩,leaf_adv330B0Span2p91_3_2_valid⟩,leaf_adv330B0Span2p91_3_3_valid⟩,leaf_adv330B0Span2p91_3_4_valid⟩,⟨⟨leaf_adv330B0Span2p91_3_5_valid,leaf_adv330B0Span2p91_3_6_valid⟩,leaf_adv330B0Span2p91_3_7_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p91_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p91_3.orders model_adv330B0Span2p91_3.signs := by
    simpa only [model_adv330B0Span2p91_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p91_3.orders model_adv330B0Span2p91_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p91_3.orders model_adv330B0Span2p91_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p91_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p91_0_0_valid
    · exact cap_adv330B0Span2p91_0_1_valid
    · exact cap_adv330B0Span2p91_0_2_valid
    · exact cap_adv330B0Span2p91_3_3_valid
    · exact cap_adv330B0Span2p91_3_4_valid
    · exact cap_adv330B0Span2p91_0_3_valid
    · exact cap_adv330B0Span2p91_0_4_valid
    · exact cap_adv330B0Span2p91_3_7_valid
  have hExtra : model_adv330B0Span2p91_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p91_3.extra.bound := by
    simp only [model_adv330B0Span2p91_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p91_3.signs i (model_adv330B0Span2p91_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p91_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p91_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p91_3 valid_adv330B0Span2p91_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p91_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p91_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p91_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p91_3 p ha hb X h

#print axioms solution
