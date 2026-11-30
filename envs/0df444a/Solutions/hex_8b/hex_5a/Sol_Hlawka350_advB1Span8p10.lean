-- Prove2me | solution 1 for Hlawka350.advB1Span8p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:00:48.802268+00:00
-- url     : https://prove2.me/submissions/84ee9fd0-797d-4d19-afdd-dc5ffd0908b0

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
private def cap_adv350B1Span8_12_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_0_valid : cap_adv350B1Span8_12_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_1_valid : cap_adv350B1Span8_12_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_1) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_2_valid : cap_adv350B1Span8_12_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_3_valid : cap_adv350B1Span8_12_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_4_valid : cap_adv350B1Span8_12_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_5_valid : cap_adv350B1Span8_12_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_6_valid : cap_adv350B1Span8_12_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_12_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_12_7_valid : cap_adv350B1Span8_12_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_12_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_12 : ChartReplay 64 113 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 627340709947477230905522819481590339419506081569149920935625891224441140901981126924329679245200092369715778299800051588555456737492282702494008796487675908722382064417716202511525333782011753568650746158236204070196556770093772024127544461909452283859181677611785901679084356175585784679999495882029468232384163536528507808283727930750334804743374693480554894767697998468088743982514385137157310927850152375238160394539609246447335098467811921989190560213494490521298429585075510714517178412061930774578543344991643353665911191144957792269398524184421961245911290509076879393008541339569938053864015729529492434444310405202721236334126485354780533283365629304682146498124493449418999743795170089463000846433677674029416646507066859959835732504991370988238536257303223389122981281941624785620613854423877000371568375882897116036144755257313263408971670552116220303836330559692113065446983567097263984485002614096237291681012247469072845202101986760644143013480529528755957123732930789501835451701732251013581534320368803273448292747239290141748067063473681656010769520710578530461735883213604994894312300416381618975693486377126630433258050355260356747458855367378018457693875739628469018049443988992489698636069434485237877686958459739648303434330306806850615799515112143651871322299297219039583788379011303065388711471028829295829423281225825540915655775620545874218431771196685782817017077319352451315152640908489238463271735584375510446641590989478326213287155307064839090476442626943222323669640648926093854693509461659970769407986611598887452097343743511714287433728161546450602848910107960563416882038779316093206297151500352403055979857894265418123818381749168430969541937366508804672759402846174310393516333528311915942745177787619058245193741247008512933372858563544792047102233861074422145994393230914666616972130120043849892529095310675230297827396332193371999405413576271255282978405490795718820118693522566155269217011284358198317995411884771606516726038707232404494095522784415448348307705455991931404361886209713214231046118667068024874823518772793730614067664702675210455595117128462633312993298886399824658266380532040099255879760796329600302219521177402781706179926391304622829930999508664270689467810872822344272012767898156590435633199330314323967416856980478715252862702914686089195882726178992074880797378980884734902750532120420575673487241211825433950382498732854070440128856920857257665836450925846182121507176741954419740074606830660183772827872706195881663144806914891093201257366431192667763087883845116376169652128596274156109435361570765198725506360741786373862163160736390782925820331481454379217838741871383322379381488306107881196056909612316622731977020814567074135649455730958786671532988917842832343455847595397911162099625891843774299086608796928232068780150151882717133535987112456686720376259111559160472372413257701815762490741620579134318589788529195992887059154115091744726918249062 j.val
  caps := ![cap_adv350B1Span8_12_0,cap_adv350B1Span8_12_1,cap_adv350B1Span8_12_2,cap_adv350B1Span8_12_3,cap_adv350B1Span8_12_4,cap_adv350B1Span8_12_5,cap_adv350B1Span8_12_6,cap_adv350B1Span8_12_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_12_0 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4126370133192346569887412023563567466326575883633791982387995978654696850187910868174038904101253989646072248535975356144853841674911342498489503527799797327667922358236450831281898667087076616347407817033856536103256395779278318904394690858971266 (-237630881691357771/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_1 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4087034890926434963120637691293168772516077838846823955857390772685008266265272165170834533848624595868019980254911794063601366168545454414195978492631236162548112583889171352813441000017943574776919787386455998280747295534151865104324036068421762 (-235365632302746939/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_2 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4017513964073779340240367313059842146223591009797450239878465247116878388062750388682208902717697162467449237982979048479248293807502757679978020939151740532001765581970747975841494989459360777383064257759572200256390205743431918728789245579657346 (-7230063702813927/1562500000000000:ℚ) true)
private def leaf_adv350B1Span8_12_3 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4118439233291582866086597356114304714769652049174873976054397709420803606478018676559654391072872609762592705021637437643156176908612008460470475186867856714768351880640595101375284086663857724783249065550042400134712110782497002258834571557011584 (-474348308100581493/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_4 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4118733225006051872642779273592402467190846306724313916711900195862809663743400473654510253085575199288537188508533551316854607484832555963460912299802283111953514378526706387132808483804374923875290424444275748811675213064959201187690052630155394 (-474382178018709909/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_5 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4112786658478491583034944306521072388127125057476572932293398670922165319670712443365544858797806675248767626181422070284771403770279022221008138506929928411055781196337555203567318686430877080707098536508937545287767040136916672987181169757601920 (-118424315758477533/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_6 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4011294008954470769534456906699087726018474937780580673007697467148901063039333254528442117642600675121669674941002726615437633803396263448050907594854144010818056958968675735496338901129586573368136515090706357820986420330756507265454321891795074 (-462007673935793649/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_7 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4089956288702909901749188465629823956095731780992915290048272811576259907738923232716818135998967852578870591606476072677308575493698604107951694780412484766635272677100165236636825093050837696402547582569406893735716480486006380610205570541097090 (-14720866786095597/3125000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_8 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4001178500825135057974630657419436014565813372005291390970653132161716677749927719470826731223451685077566143029660129451210963360160708223894795097309893796126003777385387526521988143645432701962282848520988668056069533335776979546439085808439426 (-230421300820622241/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_9 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3904772608623872152290021027310794850492022460247350444137621147262563998672492307931137687002292306618395968782725397204914659919894449825885485599562368435153102828313738266953121344805952424077001110848985072406026680006242665198044553347326082 (-89947779786761493/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_10 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4124989619782358331135572878331039571093773313445471040398846310369596260677637426248709533530837288168796001665318561529577948358047875479554618267353459327930648710113439055759254340817453304692740658886248810909678253643764525228971704568750210 (-475102760193397647/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_11 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4107320631787932793721634921414747955095306446071664650946638245903121596726026357413903621724278419867256266522381853002534963853527513423878252504440008686621654436765503389744321182019649665797750448613934035023092157601375395205147385414172800 (-473067710654944983/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_12 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3893550314286403653406536184025500807941331904629057516725234658836218927913335987233093969506184237161260070458326063498984893069658424909947156798464555769649718016774643073095352822679778678937754177906504489339901540767955688787477214607462530 (-23599108853085471/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_13 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3385117313364149488193580208223346005485384027865546476111755352615472628271402996103829833518503396086577241456568196997086106593933410570239262281778491700375260456510387524662963156711809907244039023852242415780123012485161376656570870246744194 (-115403471761297803/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_14 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3320119696614672468042925888799985241592803526573575975418448517635710000429216646157060961589610797521857018607747311811544079715811490336932232678797727289796684117968707291236733635591154565102206514902068976391406302701879550401951112006316162 (-228950232862664637/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_15 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4073864364262654702822280361810034649629659435672665335077230964599169381675646405667899737312524610050354100959301881100944941060569013113732793359395108556952392445577904175562096819369438045450269157394731887974868557988112016999639074030895234 (-18768572964692253/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_16 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 4126495080322169177935861578324271593869400430777910629595171798315130239200138764308307645305407353622126185716017700831879816266674982014380732470267177407374381962403772107770357133164976598539695884416317395118277421568172081592766123182239874 (-95055232434047367/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_12_17 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3903650584960883260801461130406782725311801992499430792970107591063781713625516413458842828550705375877146897796371155743836063326497798993724898972415111239630237133051909244093428416839500020111747611652400582963970785851867796311497147935178882 (-224804831656229661/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_12 : ChartTree 113 8 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 2 false
                          (.leaf leaf_adv350B1Span8_12_0)
                          (.leaf leaf_adv350B1Span8_12_1))
                        (.leaf leaf_adv350B1Span8_12_2))
                      (.leaf leaf_adv350B1Span8_12_3))
                    (.split 0 false
                      (.leaf leaf_adv350B1Span8_12_4)
                      (.leaf leaf_adv350B1Span8_12_5)))
                  (.leaf leaf_adv350B1Span8_12_6))
                (.leaf leaf_adv350B1Span8_12_7))
              (.leaf leaf_adv350B1Span8_12_8))
            (.leaf leaf_adv350B1Span8_12_9))
          (.leaf leaf_adv350B1Span8_12_10))
        (.split 1 false
          (.leaf leaf_adv350B1Span8_12_11)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350B1Span8_12_12)
              (.leaf leaf_adv350B1Span8_12_13))
            (.leaf leaf_adv350B1Span8_12_14))))
      (.leaf leaf_adv350B1Span8_12_15))
    (.split 0 true
      (.leaf leaf_adv350B1Span8_12_16)
      (.leaf leaf_adv350B1Span8_12_17))

private theorem support_adv350B1Span8_12 : ∀ j, ((model_adv350B1Span8_12.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_12_0_valid : leaf_adv350B1Span8_12_0.Valid model_adv350B1Span8_12 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_12_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_1_valid : leaf_adv350B1Span8_12_1.Valid model_adv350B1Span8_12 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_12_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_2_valid : leaf_adv350B1Span8_12_2.Valid model_adv350B1Span8_12 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv350B1Span8_12_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_3_valid : leaf_adv350B1Span8_12_3.Valid model_adv350B1Span8_12 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_12_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_4_valid : leaf_adv350B1Span8_12_4.Valid model_adv350B1Span8_12 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B1Span8_12_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_5_valid : leaf_adv350B1Span8_12_5.Valid model_adv350B1Span8_12 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B1Span8_12_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_6_valid : leaf_adv350B1Span8_12_6.Valid model_adv350B1Span8_12 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_12_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_7_valid : leaf_adv350B1Span8_12_7.Valid model_adv350B1Span8_12 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_12_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_8_valid : leaf_adv350B1Span8_12_8.Valid model_adv350B1Span8_12 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_12_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_9_valid : leaf_adv350B1Span8_12_9.Valid model_adv350B1Span8_12 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_12_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_10_valid : leaf_adv350B1Span8_12_10.Valid model_adv350B1Span8_12 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_12_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_11_valid : leaf_adv350B1Span8_12_11.Valid model_adv350B1Span8_12 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B1Span8_12_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_12_valid : leaf_adv350B1Span8_12_12.Valid model_adv350B1Span8_12 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_12_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_13_valid : leaf_adv350B1Span8_12_13.Valid model_adv350B1Span8_12 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_12_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_14_valid : leaf_adv350B1Span8_12_14.Valid model_adv350B1Span8_12 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350B1Span8_12_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_15_valid : leaf_adv350B1Span8_12_15.Valid model_adv350B1Span8_12 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_12_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_16_valid : leaf_adv350B1Span8_12_16.Valid model_adv350B1Span8_12 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) leaf_adv350B1Span8_12_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_12_17_valid : leaf_adv350B1Span8_12_17.Valid model_adv350B1Span8_12 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_12) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv350B1Span8_12_17 (by decide +kernel)

private theorem valid_adv350B1Span8_12 : tree_adv350B1Span8_12.Valid model_adv350B1Span8_12 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_12_0_valid,leaf_adv350B1Span8_12_1_valid⟩,leaf_adv350B1Span8_12_2_valid⟩,leaf_adv350B1Span8_12_3_valid⟩,⟨leaf_adv350B1Span8_12_4_valid,leaf_adv350B1Span8_12_5_valid⟩⟩,leaf_adv350B1Span8_12_6_valid⟩,leaf_adv350B1Span8_12_7_valid⟩,leaf_adv350B1Span8_12_8_valid⟩,leaf_adv350B1Span8_12_9_valid⟩,leaf_adv350B1Span8_12_10_valid⟩,⟨leaf_adv350B1Span8_12_11_valid,⟨⟨leaf_adv350B1Span8_12_12_valid,leaf_adv350B1Span8_12_13_valid⟩,leaf_adv350B1Span8_12_14_valid⟩⟩⟩,leaf_adv350B1Span8_12_15_valid⟩,⟨leaf_adv350B1Span8_12_16_valid,leaf_adv350B1Span8_12_17_valid⟩⟩

theorem middlePrimal_replay_adv350B1Span8_12 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_12.orders model_adv350B1Span8_12.signs := by
    simpa only [model_adv350B1Span8_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_12.orders model_adv350B1Span8_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_12.orders model_adv350B1Span8_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_12.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_12_0_valid
    · exact cap_adv350B1Span8_12_1_valid
    · exact cap_adv350B1Span8_12_2_valid
    · exact cap_adv350B1Span8_12_3_valid
    · exact cap_adv350B1Span8_12_4_valid
    · exact cap_adv350B1Span8_12_5_valid
    · exact cap_adv350B1Span8_12_6_valid
    · exact cap_adv350B1Span8_12_7_valid
  have hExtra : model_adv350B1Span8_12.extra.eval (chartPoint p X)≤model_adv350B1Span8_12.extra.bound := by
    simp only [model_adv350B1Span8_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_12.signs i (model_adv350B1Span8_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_12 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_12 valid_adv350B1Span8_12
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_12 p ha hb X h

#print axioms solution
