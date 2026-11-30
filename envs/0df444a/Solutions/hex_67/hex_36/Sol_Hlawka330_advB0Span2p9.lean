-- Prove2me | solution 1 for Hlawka330.advB0Span2p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:20:24.252208+00:00
-- url     : https://prove2.me/submissions/2e2da75c-15c2-4cab-b2a3-7559ac711ed1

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
private def cap_adv330B0Span2p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_0_valid : cap_adv330B0Span2p9_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_1_valid : cap_adv330B0Span2p9_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_2_valid : cap_adv330B0Span2p9_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_3_valid : cap_adv330B0Span2p9_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_4_valid : cap_adv330B0Span2p9_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_5_valid : cap_adv330B0Span2p9_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_6_valid : cap_adv330B0Span2p9_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p9_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p9_0_7_valid : cap_adv330B0Span2p9_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p9_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p9_0 : ChartReplay 64 89 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 693897444397240969559901456034811422009190347157667731213854410669946310672236572841619971003108519742643346672095944342279134665678532725165254484392306863507144410666047776466372011910550766578997994655863947393633861468392544359861665591889991008021427126727659941667633329547916339757124040527355400486137595772249365682613719477407163004541621063241063976664603273229809480021759046515722011989115747298628754186896907307624113335773123689492901745713990834568787818856948632471906463998446719788742013928674740450682660142539392857229376581426173548727842533032676282505208802466480635633193555087807086277017654973002595400019722805067738997779236078915985418559374929028647710754003294703038192401911317194136476481147931355076200707781559036159515406324581915795795277077589430800375372732427566800843604239593228767156422861721796857049867771248192123305662085986095256099480222483274098737892970456695382731862671068483989312139354599252980392294841181477582674399677760072195980376272355987743927480069379816736052039772587641771116033106773979669509581739124452758497803168397425094781884679523710093252272344729400311747795083587821927448553330905424979494885446686326469699161237816897643735643204379475863713155136984409312103999029791882727952914398065816518705687420744657036811756958337264447050788257693791904809306462544960196243245584518662542479651723704257328035090392351444824160746261727869463012269892605965385861365471891268522722152562173473379922312879209935676080393844290022338462093781077803968780824020912259992685178344849953716408881875714900855766244176479601082406298855314843923233200929310549190994474820120373221405324916866850562683024269730121577134753167448244702951511577552853111229857500808272520467137068369316621316562604699070818992233246238014235160497774855390807075439489804562030019267815746114264033445885971427219307760410214005124597331618493764615209792766521941870877829792433274533049078345078083280374856560329648905102956655550004699659593804057137341217966150384837395518322680386720033018473065967557302266687792932492701980136568503581624793712369605323113702156052118952942276047017063696246587222703243998780515303627674218909429233511167035474085053794130809399560680592345086072257398650506533725155429948097791862188326423729379147950 j.val
  caps := ![cap_adv330B0Span2p9_0_0,cap_adv330B0Span2p9_0_1,cap_adv330B0Span2p9_0_2,cap_adv330B0Span2p9_0_3,cap_adv330B0Span2p9_0_4,cap_adv330B0Span2p9_0_5,cap_adv330B0Span2p9_0_6,cap_adv330B0Span2p9_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p9_0_0 : ReplayLeaf 89 8 := (decodeReplayLeaf 12 7381145975715248568048598234932758098771194333925299141953827064411070511634588627364495250341699757937524527672068960812854708562405088777506482261046775323257449685651586004811940096 (-2084615239206641828529/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_1 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 384085914976638088504037136539803570785945831121248879593303590398222933489651258770367938669317479779118378013886833838082595345472291204561738185867655852248213189538854616946082521017810375544922045399982969105797001008154293602651286021501185 (-418521291790242109317/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_2 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 561484063078935123886331204711015408968393348497264295155238614818464421358443683216496123046031342667288832990434783312924340114769076838504595628678292570474226821462751803483630875559534927692635036971899193254919899213670226548788213311717633 (-2089279799103737625117/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_3 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 702862743279795578215500804843573661759434835433815947966347212307756327530517631647676134040530680401494707705668593054593119543177777185764025821872606676069972112713459140972939419009213610959705608175309253274492505886768048386201199364096130 (-1029165743689215094827/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_4 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1448115225702740956626175934500458118128130713350038987521231308278901602924506788114604504838290200596219843375414046118155451800543719228101060658499816464954746357771245516894065588006070000044551789155809449438766047603692002649487758869037312 (-1019794778508261801189/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_5 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 294371896197397262257187174623800608807794498094251004954969147239975446789949614418488775205906568723736713929546278155423622575946175794824083526833705945383114138925786297583630771849435205644811927928042765912531450745016592273494400290685185 (-1023181916420298729087/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_6 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1420524440607640842586158709457388110730816795357889290903249966250759326342003174126926284555496799072649582777982376330416930952391458358276465587023872681009507174107930060729636788307125513868839794544778159423443994871244041267513202707476609 (-204005745076600844061/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_7 : ReplayLeaf 89 8 := (decodeReplayLeaf 13 20392738051063756225379044535024640487268008703483013981838157153749166385412835647034536108250563784989831613741710490321544347793382148055560389443018952723836018068850397810769368172650269649584257 (-49645936463479731303/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_8 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2801989996172715418522084989006373361583506810510405630722126329082035632460253407570154049536102991324173036531025574266076911185363787696325962271595898208105811693905823277230539181829037022835991396135763314879670506058164437159595489131397380 (-20845148802326805471/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_9 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1752503624924723994048054634876803903751278675735361777867896750555638090966465233390857419797416005804420062397716205761233804535641946785342144633378984062155449658042632493944000264653074534129327021835744164347815622342607230582529912949866756 (-1031515816530370482249/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_10 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 384386340283157250102017774642636333175214362836015320105708593464770799397843686818230550480915136651517413435969748147937360122166523359240817295591524788275509201874964214962108293292660756349565914779972301913071590158562960964386904819421440 (-104630957873846961339/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_11 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 569573380416342338329571250018282876989307759375720506866985033952575410380741976324930786051241852060911900994154426136420148115156953608479773089873464082456683398905003188637641021581317462929099033473834855402080848135660284045939265168765184 (-2090699272468580982807/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_12 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1693253862663320677243134259236686541643808550832236489963615012359842901948488715548629780264556714976991214720533054470584934668036998297607738865944867918917406548840495363870791068977863510053054401895976822142666033590394937802852947764347136 (-2061822241062337749/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_13 : ReplayLeaf 89 8 := (decodeReplayLeaf 11 308031408449517167607114433149410443575242745050186549093642130179472532007479070714534853083040025645649492934140952284719532986085120279639611154913353687843895148801 (-1024205120789617351401/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_14 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2980680098118314380873708175378859959688398091937435607517974826380005263490575921233228043413250097408587722414263095987656667118754728031718052903858687443319290417726788175000399730576093957746401482094187357299283989667851842397375499126079744 (-1040510463192810443277/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_15 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1456425863816069840960294068370674291712672790583691019091483661867339056662522544315618206914204930904021664277172133348498447168937053471677284322033853356579644740016167681845082558629122695889374897049954010113274574563003369950751280997761281 (-2091929258356591159593/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_16 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 297941211391909989419243235237578495237752850084938043601106263904616233537990873508294605817208944208159694139148293259779480155658966628775177635414553529813554659529560752198539396977971149459919196749087607607045133618386745595080142196854914 (-2046427516206218008083/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_17 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1348135616375561564815932161147629349344642524259160479090616300505428590105963940977089745278524299923153664571108060470698552285776941820914334313013481241223583328528433620480044404903129821200327735792616673039946145563409946528560674863481092 (-523655029813310328801/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_18 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1432350997706157366386501401500716665482308092073411752985514788174345423555638973831473451330134764807190478037445975193981151149825483688124405365842220693562963799292515696832555495489606738305305759322724104822130542924678324156733625241821313 (-1032144809198093266233/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_19 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 120472033307744223369555093018247013997302836091525735436827096405056141023944712922053788148738590407003925026837302617584687577362532378895218968582929703038971963950067665364048960331787806900634045210944577038521423500904958009337392754360580 (-521150809367232469851/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p9_0_20 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 318596323787285330949956933717183465076239589538455084763856772023256913695700743347744865195301318815544817554373802165546565803201343877187134866191582339265651349228056328917435581446072592340852431516575827594122869291862500893990260446494980 (-41533216462742228469/10000000000000000000:ℚ) true)

private def tree_adv330B0Span2p9_0 : ChartTree 89 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p9_0_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p9_0_1)
              (.leaf leaf_adv330B0Span2p9_0_2))
            (.leaf leaf_adv330B0Span2p9_0_3)))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p9_0_4)
          (.leaf leaf_adv330B0Span2p9_0_5)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p9_0_6)
          (.leaf leaf_adv330B0Span2p9_0_7))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p9_0_8)
          (.leaf leaf_adv330B0Span2p9_0_9))))
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p9_0_10)
              (.leaf leaf_adv330B0Span2p9_0_11))
            (.leaf leaf_adv330B0Span2p9_0_12))
          (.leaf leaf_adv330B0Span2p9_0_13))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p9_0_14)
          (.leaf leaf_adv330B0Span2p9_0_15)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p9_0_16)
          (.leaf leaf_adv330B0Span2p9_0_17))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p9_0_18)
          (.split 1 false
            (.leaf leaf_adv330B0Span2p9_0_19)
            (.leaf leaf_adv330B0Span2p9_0_20)))))

private theorem support_adv330B0Span2p9_0 : ∀ j, ((model_adv330B0Span2p9_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p9_0_0_valid : leaf_adv330B0Span2p9_0_0.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p9_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_1_valid : leaf_adv330B0Span2p9_0_1.Valid model_adv330B0Span2p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p9_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_2_valid : leaf_adv330B0Span2p9_0_2.Valid model_adv330B0Span2p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p9_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_3_valid : leaf_adv330B0Span2p9_0_3.Valid model_adv330B0Span2p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p9_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_4_valid : leaf_adv330B0Span2p9_0_4.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p9_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_5_valid : leaf_adv330B0Span2p9_0_5.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv330B0Span2p9_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_6_valid : leaf_adv330B0Span2p9_0_6.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p9_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_7_valid : leaf_adv330B0Span2p9_0_7.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p9_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_8_valid : leaf_adv330B0Span2p9_0_8.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_adv330B0Span2p9_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_9_valid : leaf_adv330B0Span2p9_0_9.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p9_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_10_valid : leaf_adv330B0Span2p9_0_10.Valid model_adv330B0Span2p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p9_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_11_valid : leaf_adv330B0Span2p9_0_11.Valid model_adv330B0Span2p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p9_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_12_valid : leaf_adv330B0Span2p9_0_12.Valid model_adv330B0Span2p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p9_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_13_valid : leaf_adv330B0Span2p9_0_13.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p9_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_14_valid : leaf_adv330B0Span2p9_0_14.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p9_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_15_valid : leaf_adv330B0Span2p9_0_15.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv330B0Span2p9_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_16_valid : leaf_adv330B0Span2p9_0_16.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p9_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_17_valid : leaf_adv330B0Span2p9_0_17.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p9_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_18_valid : leaf_adv330B0Span2p9_0_18.Valid model_adv330B0Span2p9_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p9_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_19_valid : leaf_adv330B0Span2p9_0_19.Valid model_adv330B0Span2p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p9_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p9_0_20_valid : leaf_adv330B0Span2p9_0_20.Valid model_adv330B0Span2p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p9_0_20 (by decide +kernel)

private theorem valid_adv330B0Span2p9_0 : tree_adv330B0Span2p9_0.Valid model_adv330B0Span2p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p9_0_0_valid,⟨⟨leaf_adv330B0Span2p9_0_1_valid,leaf_adv330B0Span2p9_0_2_valid⟩,leaf_adv330B0Span2p9_0_3_valid⟩⟩,⟨leaf_adv330B0Span2p9_0_4_valid,leaf_adv330B0Span2p9_0_5_valid⟩⟩,⟨⟨leaf_adv330B0Span2p9_0_6_valid,leaf_adv330B0Span2p9_0_7_valid⟩,⟨leaf_adv330B0Span2p9_0_8_valid,leaf_adv330B0Span2p9_0_9_valid⟩⟩⟩,⟨⟨⟨⟨⟨leaf_adv330B0Span2p9_0_10_valid,leaf_adv330B0Span2p9_0_11_valid⟩,leaf_adv330B0Span2p9_0_12_valid⟩,leaf_adv330B0Span2p9_0_13_valid⟩,⟨leaf_adv330B0Span2p9_0_14_valid,leaf_adv330B0Span2p9_0_15_valid⟩⟩,⟨⟨leaf_adv330B0Span2p9_0_16_valid,leaf_adv330B0Span2p9_0_17_valid⟩,⟨leaf_adv330B0Span2p9_0_18_valid,⟨leaf_adv330B0Span2p9_0_19_valid,leaf_adv330B0Span2p9_0_20_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p9_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p9_0.orders model_adv330B0Span2p9_0.signs := by
    simpa only [model_adv330B0Span2p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p9_0.orders model_adv330B0Span2p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p9_0.orders model_adv330B0Span2p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p9_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p9_0_0_valid
    · exact cap_adv330B0Span2p9_0_1_valid
    · exact cap_adv330B0Span2p9_0_2_valid
    · exact cap_adv330B0Span2p9_0_3_valid
    · exact cap_adv330B0Span2p9_0_4_valid
    · exact cap_adv330B0Span2p9_0_5_valid
    · exact cap_adv330B0Span2p9_0_6_valid
    · exact cap_adv330B0Span2p9_0_7_valid
  have hExtra : model_adv330B0Span2p9_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p9_0.extra.bound := by
    simp only [model_adv330B0Span2p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p9_0.signs i (model_adv330B0Span2p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p9_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p9_0 valid_adv330B0Span2p9_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p9_0 p ha hb X h

#print axioms solution
