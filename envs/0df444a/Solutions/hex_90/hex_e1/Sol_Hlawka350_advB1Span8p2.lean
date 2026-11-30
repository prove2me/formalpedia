-- Prove2me | solution 1 for Hlawka350.advB1Span8p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:53:33.881721+00:00
-- url     : https://prove2.me/submissions/97b11877-67fc-4e8e-946a-e443f2c3cfd3

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_0_valid : cap_adv350B1Span8_2_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_1_valid : cap_adv350B1Span8_2_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_2_valid : cap_adv350B1Span8_2_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_2) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_3_valid : cap_adv350B1Span8_2_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_4_valid : cap_adv350B1Span8_2_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_4) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_5_valid : cap_adv350B1Span8_2_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_6_valid : cap_adv350B1Span8_2_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_2_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_2_7_valid : cap_adv350B1Span8_2_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_2_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_2 : ChartReplay 64 70 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 755471333188325675801215246378184231182944266870287483851419481333783040223287676907904548310521811325637010097586318022168136052746436894492954681353326416192478738397523345561610453161306875621106533014565797389983598784982472942720306571522074319103247885634177771168726056027723778217537966232450066436343177799670349182816589346549227218042641619572617957979910557970103285558596040348878695080844193305586176167358393244356153647708649348786924843370840248106626414327884669122546063927152541952792405355582355163370391070249668491136767452738807137081411454097172241745966886242064983193548042174358666891729591186206801063587313866517603804886159234266867146393629757138625882487234030707346269459583831276472124771117740270024566939285492719772691779963116047662828220923115575328458253647870647154791399907256761382853047766426522519547977588435004662290316868466371981398324248147526698100973620508143215176708745457741064624956135379828892822566215769672442785371469324446889066638603165452250781900305352319209959752961746691398760047413289942582066410013553139273926875475707264262535233894983587711804317326933102058041005259740222944301001547376697022975210341762806502328235590721194210060883108120432614892722454163332946189160331696508926479710466991949814957513865714345606736027148396339108066387897880787473564230777165004210642122257487166479304638928326894833592021694650300489746052677505232356627255340274472369264226299824516555961575636889244471314049284397637499614561813836217932549764395876782677662157271096928853373714431725069017939843031831977118895786438393868467410802946358462717896048637437243044967649786788194605421376106244695283865313793878908905610284019850761021750702075786527677094400205696518820833343952376791387282566484263183490085142572424082080448797958906422 j.val
  caps := ![cap_adv350B1Span8_2_0,cap_adv350B1Span8_2_1,cap_adv350B1Span8_2_2,cap_adv350B1Span8_2_3,cap_adv350B1Span8_2_4,cap_adv350B1Span8_2_5,cap_adv350B1Span8_2_6,cap_adv350B1Span8_2_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_2_0 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 441026981428382080097447135913411578940023186234956958919014870068131872719946499012157195469998257108623918041507653815438942100596980016585526651481509849003178349978862958860370979838056354632279750246517766875170949307326345435925634434842754 (-2373594062052831045321/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_1 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1373736468007211240306402188522162611426005579718519333108079406410226986136140164107431951941697407901124794871030928658286284035831117542032142209097752149012210891417931261172344838539502552235574577111751775697839056459003809288720936457044226 (-471179023762712157/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_2 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 989201582792983197551385828039232234478816287434648715241230122714845332910464220037771098702475227749861692034851445616228160363461959407286459181815042867852109666893507424687021065622133006176320134863263155728450656015112831349776974918041858 (-1175428685255501721747/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_3 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1960374286422105545160371647369927976536352140913893554007913872561569702858629029313580328528493199589394593425672495982199286416339970331426262906835582300959510620937547307851211256216066773802856634471798460267469693699418176756029515676877058 (-93217417279325236719/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_4 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 857750690487014642347925927026719554543225202424729634300824099823231936266278200555989389667626078508058769373812841330186310168395781508502916764745909990823396763078009236628787288637640642509766201867003239568313213372035262891314200896192770 (-1176669262927312905723/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_5 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 436057565531484078623825705272088938832018474249166436871199912455410711568220053333427710986868925669539802494087816394906249432195018931795902919153160115213095204313462907611598921031026273178258630101971012563946850445314428504334106699821313 (-2366862005926803423249/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_6 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1735329971424322427094621779347678129872931598084291682269521628524080670698047182121434332375866303278981743486116463457505059089852264558557844767385719413603762857332648683805223050819979500621594321358217158003799098652590253456931490803843328 (-58052299823982886791/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_7 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 661238705059798552553438520779946709921309397464565058607652211343548995922128047602786606839094955748244906213076452022672013070600716323495334508090219217188246479460347146106105112820387736261426432958098612060526386682200022245578742837367042 (-296366593280348221527/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_8 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 345854072817780391602823590006475633432128218382437979955420584726569833640128110272380216280984576122272021343517372235272078285998450320626332796584997313571589268878558898710520082371518627384616068209648950661966192182429002807779668269342849 (-59005894946457997623/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_9 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1394304375276331574052429184645393409142391284551119990351158427510005352831504385402394635704960788364558058233626486091886939649950314242926123616139583289689306054713728285241746849000735934329766749247401593185501434163461661116247522065744132 (-592193091651945938001/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_10 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1129553336677318041211212300226870991723433682869217209971188739904713727706197617570508157088625750760756010297299199334068802085919908107987663475408208931998778323728512133237372231066804431013138628414752754713470249033843202575983732964180228 (-590927566354991648259/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_11 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1330972694210887628833699221190990584701713774067819357678317490240058280171509143271861666731380124493176405800423734821608501099320395866173212162938663525949871130738110125757027841224568910331390361075365340097215294198582635200879650465984772 (-117544021520690660133/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_12 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 674347526543143865762394352141883344902688604735263783687767582306597082551318636181651924795104949700613739781396395356024927835871513218886700060233968424776799753083499141072567953473473345072059037144735349326506401470690585811565866710233348 (-297021053411684002743/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_13 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 562155266453626398782121261566385167341157056353094037038784816661085616244063385753128112707995814771942205531288241903206858913132823667727007083818147628370227520040235885923122835222248033244898105824381081994966341717280856927866061515464964 (-23506905098162411781/5000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_2_14 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 510094144689494895603629721459936239342048467502974039619468878199177739206508101177786866244484952940776212338554930158352469949359702086376777526306853724803266647632089287361408527302190204495496786882777949644752104030941237908637651905810692 (-1181107847440468983891/250000000000000000000:ℚ) true)

private def tree_adv350B1Span8_2 : ChartTree 70 8 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv350B1Span8_2_0)
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B1Span8_2_1)
            (.leaf leaf_adv350B1Span8_2_2))
          (.split 2 false
            (.leaf leaf_adv350B1Span8_2_3)
            (.leaf leaf_adv350B1Span8_2_4))))
      (.split 1 false
        (.leaf leaf_adv350B1Span8_2_5)
        (.split 0 false
          (.leaf leaf_adv350B1Span8_2_6)
          (.leaf leaf_adv350B1Span8_2_7))))
    (.split 0 false
      (.leaf leaf_adv350B1Span8_2_8)
      (.split 2 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B1Span8_2_9)
            (.leaf leaf_adv350B1Span8_2_10))
          (.leaf leaf_adv350B1Span8_2_11))
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv350B1Span8_2_12)
            (.leaf leaf_adv350B1Span8_2_13))
          (.leaf leaf_adv350B1Span8_2_14))))

private theorem support_adv350B1Span8_2 : ∀ j, ((model_adv350B1Span8_2.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_2_0_valid : leaf_adv350B1Span8_2_0.Valid model_adv350B1Span8_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B1Span8_2_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_1_valid : leaf_adv350B1Span8_2_1.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv350B1Span8_2_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_2_valid : leaf_adv350B1Span8_2_2.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_2_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_3_valid : leaf_adv350B1Span8_2_3.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_adv350B1Span8_2_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_4_valid : leaf_adv350B1Span8_2_4.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_adv350B1Span8_2_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_5_valid : leaf_adv350B1Span8_2_5.Valid model_adv350B1Span8_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv350B1Span8_2_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_6_valid : leaf_adv350B1Span8_2_6.Valid model_adv350B1Span8_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350B1Span8_2_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_7_valid : leaf_adv350B1Span8_2_7.Valid model_adv350B1Span8_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350B1Span8_2_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_8_valid : leaf_adv350B1Span8_2_8.Valid model_adv350B1Span8_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350B1Span8_2_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_9_valid : leaf_adv350B1Span8_2_9.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_adv350B1Span8_2_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_10_valid : leaf_adv350B1Span8_2_10.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_2_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_11_valid : leaf_adv350B1Span8_2_11.Valid model_adv350B1Span8_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv350B1Span8_2_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_12_valid : leaf_adv350B1Span8_2_12.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B1Span8_2_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_13_valid : leaf_adv350B1Span8_2_13.Valid model_adv350B1Span8_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_2_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_2_14_valid : leaf_adv350B1Span8_2_14.Valid model_adv350B1Span8_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv350B1Span8_2_14 (by decide +kernel)

private theorem valid_adv350B1Span8_2 : tree_adv350B1Span8_2.Valid model_adv350B1Span8_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B1Span8_2_0_valid,⟨⟨leaf_adv350B1Span8_2_1_valid,leaf_adv350B1Span8_2_2_valid⟩,⟨leaf_adv350B1Span8_2_3_valid,leaf_adv350B1Span8_2_4_valid⟩⟩⟩,⟨leaf_adv350B1Span8_2_5_valid,⟨leaf_adv350B1Span8_2_6_valid,leaf_adv350B1Span8_2_7_valid⟩⟩⟩,⟨leaf_adv350B1Span8_2_8_valid,⟨⟨⟨leaf_adv350B1Span8_2_9_valid,leaf_adv350B1Span8_2_10_valid⟩,leaf_adv350B1Span8_2_11_valid⟩,⟨⟨leaf_adv350B1Span8_2_12_valid,leaf_adv350B1Span8_2_13_valid⟩,leaf_adv350B1Span8_2_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_2 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_2.orders model_adv350B1Span8_2.signs := by
    simpa only [model_adv350B1Span8_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_2.orders model_adv350B1Span8_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_2.orders model_adv350B1Span8_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_2.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_2_0_valid
    · exact cap_adv350B1Span8_2_1_valid
    · exact cap_adv350B1Span8_2_2_valid
    · exact cap_adv350B1Span8_2_3_valid
    · exact cap_adv350B1Span8_2_4_valid
    · exact cap_adv350B1Span8_2_5_valid
    · exact cap_adv350B1Span8_2_6_valid
    · exact cap_adv350B1Span8_2_7_valid
  have hExtra : model_adv350B1Span8_2.extra.eval (chartPoint p X)≤model_adv350B1Span8_2.extra.bound := by
    simp only [model_adv350B1Span8_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_2.signs i (model_adv350B1Span8_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_2 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_2 valid_adv350B1Span8_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_2 p ha hb X h

#print axioms solution
