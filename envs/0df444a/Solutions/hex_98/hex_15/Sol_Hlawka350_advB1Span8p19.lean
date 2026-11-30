-- Prove2me | solution 1 for Hlawka350.advB1Span8p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:15:53.556081+00:00
-- url     : https://prove2.me/submissions/60320f67-1d6a-4bae-94d5-785295d7587d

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
private def cap_adv350B1Span8_48_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_0_valid : cap_adv350B1Span8_48_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_1_valid : cap_adv350B1Span8_48_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_2_valid : cap_adv350B1Span8_48_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_2) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_3_valid : cap_adv350B1Span8_48_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_4_valid : cap_adv350B1Span8_48_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_5_valid : cap_adv350B1Span8_48_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_6_valid : cap_adv350B1Span8_48_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_7_valid : cap_adv350B1Span8_48_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_8_valid : cap_adv350B1Span8_48_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_8) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_48_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_48_9_valid : cap_adv350B1Span8_48_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_48_9) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_48 : ChartReplay 64 90 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 41242837361039148547993989675555346721224891295811258212981292417370433332755916971158724088025018513822580634911550119928262365636294800665184488379643723884297624065267096749712616496336793856809487437216954848963174731193961044710304096766512935508212255453570592896034798527728794884177406654200105007228549436430091684494624575180618786808920253322166056627397283583814781832691324730308582062593532136541894097722591013899938002856647632287761187361966221690859885482146370042174032222592106653136366187895304759296215579168126783834878944775335613001679172277029415761670369050389133539790471538260909976671725912853834263694247147629301609940669117072647036718777062006506884148100903135296398014333228169963564592294431874580273616303939841910321314140838595420530665321834543709814812754929867233441024908848959368253775955830093706324402985383929493010664931451194718345720199774308571064326355727515642940885331782833435374054199939820642382517433472011155811713325900291549493340015215860828485358054082336300684104623278951101609019820295263599099407600623325153755812057625985138462827848404915957130782690609908265014662823433573727991389373489214891957684797319053443967717179575431576296175491495669165569240019967277170990306796642945458181465728006066990804544803567967731009373577623622382846111405169866056446339938344475213109966365840077906409412069072887877347413570222759939645256609805177748537745114902157374082477796069858380201824590528471584973968165604491835380779248354302297668239847081222861788224602721213618017438421446506884861877745911653957029743863213494644649358741434149615405212770855588792861660621281797255989716284404922186314084674240594540209315211618515002764911458772309336563427776273945433524841278999537388981939479042326657824000375603128651361451226891717369656946525789776043654881807595167723158563783013016139829251886025946519607173949690997057934569585341199158388500737819518754427903621247806364799027251333675638470741901024296782839787394928621195653180519249705778835830588992840923751512796308722951412945292890933256418096844300026441343070684484657879790684901531868799745450927935309342976388197117710252743016585448344292254443203045334096227839403600580403655862524987997367406657291071145639469311352712030362702862828768862561899333045619520784617116694815 j.val
  caps := ![cap_adv350B1Span8_48_0,cap_adv350B1Span8_48_1,cap_adv350B1Span8_48_2,cap_adv350B1Span8_48_3,cap_adv350B1Span8_48_4,cap_adv350B1Span8_48_5,cap_adv350B1Span8_48_6,cap_adv350B1Span8_48_7,cap_adv350B1Span8_48_8,cap_adv350B1Span8_48_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_48_0 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4122986819134806922207324863470834366364928568455117202316506606752990843520964401310072525987137604300528969185770962856624941708637235290733895827801891730070900043737019947707285306376904002934958416586507068571584088023075660603285117601939712 (-4748720888906367/1000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_1 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4068352677301388398784876182404600173336303494852498380630597386047076595821120004369938462430015463738552106648966508065198918341717402164880533838612282275162476010269229061482675562356515464938063020838930972645811446625991239341121816705990912 (-46857950511457389/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_2 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4098798284216359149378896193479358683254246732657735450662366082090044695482317797979887133745829012783748766961267175644369352127824796665555927133455278335244164630142717767152094429566642935050894912897342121124056202003499805943055929082740992 (-472086126768234339/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_3 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3931338967907857586816898223174164849872728012892453230027845396751347670751094228912328266605988418831573605194829663894769882397491151712441212972471653485835596456062691929868365019595674188445304112124940774676093873549845879550425764213129472 (-90559746067644747/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_4 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4026630676572477164652197864736784043741822609672385846764189649989658063660679305567513893065533628439127478174869006210780776859135240233567983572349195321395295202269805349370033572379393169621616225069436464898943872795878916201154771774926978 (-46377411360910749/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_5 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3582470171877054710995076772510523356067864975214113121091909458985661756619259310276742418478835305076583145715245276699608044630387115029204826346583443623067505771148241533459813191911290895261916117381018268124754432319197863336848761703989508 (-93619803137161311/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_6 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4125834712470931996176744599266445493596980415263304838736470607816363646626122790275894588154947926750864775439475150476050205452806860144656720575164715572391029981864674888310399375608512652432512248349779835828589351782325429686714104432132352 (-95040020255706508563/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_7 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3935359650376227322321428229243423202374935211731353402905506198693120556028599393189899659766374422300195796215238813985496830722189821103601378028817246971648291563315870058275118548956846570767036426002487014854089440238197235392358573575942273 (-93749469691914446631/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_8 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4113001571709295765723827393179157549255761153549674260769743894631675419437264081353672736099993148265446042618501177113041667184725553036199697928743131956535701612011967730470106752690385380738861535418236278804587140157546940556511660857364608 (-4737220298482068381/1000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_9 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3166059156229621567987428362843235914657352435774898508840914145470423784501843032872149289394024166334173151982735705981485202650565500254438493175759274345752764637105342488793934181124476714422677540713936451740048453113970940898906162734399752 (-46841220947282916021/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_10 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 2295622725284221714010483272570929399351609099193968596907394269675939712484968380425979416912744339642289740117513072467801497553607421267284420482013443429054359895684987756793471495603782310504118819555992530793859455223491805157561796563513608 (-2316058244745973553907/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_11 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3732464551851549594265473181740548628316970167741699249806962236556993968176439039785157377364642302529161406925067156780598223333363423462484279051478057793047795696987820115190693304138747834647307741447314663374720843508951998448067563443290373 (-18789224223963357039/4000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_12 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 2435532176226818796425259604698359206869737124723197520338861330116752843765813505692696177468605577961189166953257278290413729998454773726672038471025945056415768532212777705747033012987687624567579153616429755080935222536838950382857951869460744 (-1178147848100064659163/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_13 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 1891445250038092685255038390637859611499374698287931368120458171678768203457604612504056572813944991725190273908315692404733678452879259655551295481783358560477182593244579702162442723231277090031530802606866460608434043469478175341347673980317960 (-5777129090651132319/1250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_14 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 4062972813859829135582434285003938867556571160988092972286989185954153458056965771154929030453735575963036035587883198850216038376926670030149090536973736898268249782862918910431716293881702553301986220805221740060479387697180943411965159633158404 (-23397993811862271/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_15 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 3240909806180933965908319777432140936311573040187142574740046937130012590164393578043946180691960673562774581662227291788277126689366041092422126849288625053766983500578120857132112897174991203466567457248373663200463240722721332812214085710291204 (-4565161259207407779/1000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_16 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 2403527478140330078787963940589984591008427908206878047441820302718958034888949197257865884174349145069959254649868069103989972335949699863661283601391697725282896528588761609271144975800863734022170870260661058915281133581583983981999129158828292 (-9390550639904445543/2000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_48_17 : ReplayLeaf 90 10 := (decodeReplayLeaf 16 2215667241439775916432971697013022825086712766787743920186106984423872787245479801793754245935293157718629090999998094295097316339864006927460690954606456024621694921888745633580292058094454101651706920957213011002396393055202826452223743485575296 (-4742617271637504297/1000000000000000000:ℚ) true)

private def tree_adv350B1Span8_48 : ChartTree 90 10 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_adv350B1Span8_48_0)
                  (.leaf leaf_adv350B1Span8_48_1))
                (.leaf leaf_adv350B1Span8_48_2))
              (.leaf leaf_adv350B1Span8_48_3))
            (.leaf leaf_adv350B1Span8_48_4))
          (.leaf leaf_adv350B1Span8_48_5))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_48_6)
          (.leaf leaf_adv350B1Span8_48_7)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_48_8)
          (.split 2 false
            (.leaf leaf_adv350B1Span8_48_9)
            (.leaf leaf_adv350B1Span8_48_10)))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_48_11)
          (.split 2 false
            (.leaf leaf_adv350B1Span8_48_12)
            (.leaf leaf_adv350B1Span8_48_13)))))
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv350B1Span8_48_14)
          (.leaf leaf_adv350B1Span8_48_15))
        (.leaf leaf_adv350B1Span8_48_16))
      (.leaf leaf_adv350B1Span8_48_17))

private theorem support_adv350B1Span8_48 : ∀ j, ((model_adv350B1Span8_48.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_48_0_valid : leaf_adv350B1Span8_48_0.Valid model_adv350B1Span8_48 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B1Span8_48_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_1_valid : leaf_adv350B1Span8_48_1.Valid model_adv350B1Span8_48 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_48_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_2_valid : leaf_adv350B1Span8_48_2.Valid model_adv350B1Span8_48 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_48_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_3_valid : leaf_adv350B1Span8_48_3.Valid model_adv350B1Span8_48 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_48_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_4_valid : leaf_adv350B1Span8_48_4.Valid model_adv350B1Span8_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B1Span8_48_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_5_valid : leaf_adv350B1Span8_48_5.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_48_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_6_valid : leaf_adv350B1Span8_48_6.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_adv350B1Span8_48_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_7_valid : leaf_adv350B1Span8_48_7.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv350B1Span8_48_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_8_valid : leaf_adv350B1Span8_48_8.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350B1Span8_48_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_9_valid : leaf_adv350B1Span8_48_9.Valid model_adv350B1Span8_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_48_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_10_valid : leaf_adv350B1Span8_48_10.Valid model_adv350B1Span8_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_48_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_11_valid : leaf_adv350B1Span8_48_11.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350B1Span8_48_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_12_valid : leaf_adv350B1Span8_48_12.Valid model_adv350B1Span8_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_48_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_13_valid : leaf_adv350B1Span8_48_13.Valid model_adv350B1Span8_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_48_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_14_valid : leaf_adv350B1Span8_48_14.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B1Span8_48_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_15_valid : leaf_adv350B1Span8_48_15.Valid model_adv350B1Span8_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B1Span8_48_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_16_valid : leaf_adv350B1Span8_48_16.Valid model_adv350B1Span8_48 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_48_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_48_17_valid : leaf_adv350B1Span8_48_17.Valid model_adv350B1Span8_48 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_48) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) leaf_adv350B1Span8_48_17 (by decide +kernel)

private theorem valid_adv350B1Span8_48 : tree_adv350B1Span8_48.Valid model_adv350B1Span8_48 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_48_0_valid,leaf_adv350B1Span8_48_1_valid⟩,leaf_adv350B1Span8_48_2_valid⟩,leaf_adv350B1Span8_48_3_valid⟩,leaf_adv350B1Span8_48_4_valid⟩,leaf_adv350B1Span8_48_5_valid⟩,⟨leaf_adv350B1Span8_48_6_valid,leaf_adv350B1Span8_48_7_valid⟩⟩,⟨⟨leaf_adv350B1Span8_48_8_valid,⟨leaf_adv350B1Span8_48_9_valid,leaf_adv350B1Span8_48_10_valid⟩⟩,⟨leaf_adv350B1Span8_48_11_valid,⟨leaf_adv350B1Span8_48_12_valid,leaf_adv350B1Span8_48_13_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350B1Span8_48_14_valid,leaf_adv350B1Span8_48_15_valid⟩,leaf_adv350B1Span8_48_16_valid⟩,leaf_adv350B1Span8_48_17_valid⟩⟩

theorem middlePrimal_replay_adv350B1Span8_48 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_48.orders model_adv350B1Span8_48.signs := by
    simpa only [model_adv350B1Span8_48,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_48.orders model_adv350B1Span8_48.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_48.orders model_adv350B1Span8_48.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_48.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_48_0_valid
    · exact cap_adv350B1Span8_48_1_valid
    · exact cap_adv350B1Span8_48_2_valid
    · exact cap_adv350B1Span8_48_3_valid
    · exact cap_adv350B1Span8_48_4_valid
    · exact cap_adv350B1Span8_48_5_valid
    · exact cap_adv350B1Span8_48_6_valid
    · exact cap_adv350B1Span8_48_7_valid
    · exact cap_adv350B1Span8_48_8_valid
    · exact cap_adv350B1Span8_48_9_valid
  have hExtra : model_adv350B1Span8_48.extra.eval (chartPoint p X)≤model_adv350B1Span8_48.extra.bound := by
    simp only [model_adv350B1Span8_48,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_48.signs i (model_adv350B1Span8_48.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_48 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_48,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_48 valid_adv350B1Span8_48
private def cap_adv350B1Span8_49_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_49_2_valid : cap_adv350B1Span8_49_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_49_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_49 : ChartReplay 64 22 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 83302440836644806499748815923189251736656424173683906827146146027657913533778003352206627258265842227901644881748728545458225369422204880404673700347487866476268542325652763483634961756794384959315858769156946431240522066271383916229357769326216854446956233799318074235118761920057106211861118280386265092208158539048965223136168303900502590884168305146428751998551698466343368161094541988296632492666357731275402161519362432051028879995417538637654322716669510775056123446419322538434365636026425435265467945862357037108302256347200013426917545810604116425591596448864 j.val
  caps := ![cap_adv350B1Span8_48_0,cap_adv350B1Span8_48_4,cap_adv350B1Span8_49_2,cap_adv350B1Span8_48_3,cap_adv350B1Span8_48_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_49_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4094213685683645954853357286796044504747102978136991860834932716741782804468794595436485293920085833054554275915333851447181981021979816603231174634536048951599139177578816042535497992809836912949440682976389303593561588503851536186661706353705216 (-47155809345311451/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_49_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3894892616848060362268305780022534649880197557103405217504846094006627172914112294194732340047980439509390839647399757611243163367657420069155795252721566820909356147368836005818425168809778394601897784767410793776971183147155829335819574984863874 (-448600954531916673/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_49_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4011374181409254183014507443112534515086634522399780287509404276133235629279538066545138380221502539196106118597425969349144751768323706310914912002162498693544621240660902836744464618106897987191669233284941070189982723546697195394237863414563076 (-92403383677988769/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_49_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4071494848868226055021388949363107767405250414735058843678714304991064248911271793783011691196742367165330447644629438647623970043848100176456320414668975808826264635785607797053487364041099805947103038465599842858267023794862758326813145539117572 (-468941408244937521/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_49 : ChartTree 22 5 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv350B1Span8_49_0)
        (.leaf leaf_adv350B1Span8_49_1))
      (.leaf leaf_adv350B1Span8_49_2))
    (.leaf leaf_adv350B1Span8_49_3)

private theorem support_adv350B1Span8_49 : ∀ j, ((model_adv350B1Span8_49.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_49_0_valid : leaf_adv350B1Span8_49_0.Valid model_adv350B1Span8_49 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B1Span8_49_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_49_1_valid : leaf_adv350B1Span8_49_1.Valid model_adv350B1Span8_49 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_49) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_49_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_49_2_valid : leaf_adv350B1Span8_49_2.Valid model_adv350B1Span8_49 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_49) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv350B1Span8_49_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_49_3_valid : leaf_adv350B1Span8_49_3.Valid model_adv350B1Span8_49 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_49) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B1Span8_49_3 (by decide +kernel)

private theorem valid_adv350B1Span8_49 : tree_adv350B1Span8_49.Valid model_adv350B1Span8_49 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B1Span8_49_0_valid,leaf_adv350B1Span8_49_1_valid⟩,leaf_adv350B1Span8_49_2_valid⟩,leaf_adv350B1Span8_49_3_valid⟩

theorem middlePrimal_replay_adv350B1Span8_49 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_49.orders model_adv350B1Span8_49.signs := by
    simpa only [model_adv350B1Span8_49,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_49.orders model_adv350B1Span8_49.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_49.orders model_adv350B1Span8_49.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_49.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_48_0_valid
    · exact cap_adv350B1Span8_48_4_valid
    · exact cap_adv350B1Span8_49_2_valid
    · exact cap_adv350B1Span8_48_3_valid
    · exact cap_adv350B1Span8_48_6_valid
  have hExtra : model_adv350B1Span8_49.extra.eval (chartPoint p X)≤model_adv350B1Span8_49.extra.bound := by
    simp only [model_adv350B1Span8_49,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_49.signs i (model_adv350B1Span8_49.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_49 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_49,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_49 valid_adv350B1Span8_49
private def model_adv350B1Span8_50 : ChartReplay 64 45 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 4991785743849924228639358977276767050764244169042407067717684712552366176312287837542937066655038480047531431326252012682486566299706935845059660304883399660748054576816291949429927293636665289667047565106222906501191900709792991085229492860707093509509407821019764701126817781133407800296600669039545860781666787071586093218807403455584638877909952104294623386152771755938726165326347180365664747811814586593954239007228815120623949801982394643647656515112948346391078340278069330918586580571695604538764409037059183371266851406280199283926122024668052723402694569252607673564151037672802454076970728373348844917198101497873100537975459183492606202703355560184695693371630966773277790392927793202949130210840253310187736738108768236957602208278723620679171125165597579131909411708191235579558487635879019101020986101378627032141037152955853368818747500201107668436415074384292597251501199407547943275468433804897944417856686822916625419204209923099878542862728180849225391531633827636296923290199426688983558026738934238403172951596565703752912192966939506650847874593556884465816057882414212628569226286330104930479084574947147561598181304744757915733131185290336 j.val
  caps := ![cap_adv350B1Span8_48_0,cap_adv350B1Span8_48_7,cap_adv350B1Span8_48_4,cap_adv350B1Span8_48_3,cap_adv350B1Span8_48_6,cap_adv350B1Span8_48_8,cap_adv350B1Span8_48_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_50_0 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4095919681548139916869861915088870212247457118061227138830551856794988649807143811235652283086320638774812592133385134289888184800543955455145854704210572722866307362486655526347541084060207921261142856635823857587865608833998737167600225194443008 (-94350917326298307/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_1 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3971239089974573576494543617502518647784175721859643275448873920841711646121990607296138470476581645079028569473585799941296557653614990019797677171355255488009899351460528713775542094997657042334041237810049914212383504721539758630842515630641281 (-457394282961009003/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_2 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4078448598138327925049134821909498198992578223012805644089657728935033305768061273301602919861038785554737298264957507980871949785876738063431902371659290744421256552760652229549728243233268227166857433748753657444714401227641916202002113838022916 (-93948465493136086773/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_3 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 4004205831471525695279969785585659469189005424247868323569356811009075150576039234753521651543027068577404952897792998497273929579878502263194330245861792002863693779539385061180370976345502969701090111943289514799840495381258629826118382922023045 (-92238258568977177/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_4 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3993797034894868537099218021577188423871261825317682610567213486636028555035175879735645097339962750913058465730782769591084571286364722343901177618926820681974459134767444290787237766298855275049394272779463511672487558529118475940014913920942597 (-1171772893678849484451/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_5 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 1627797220842161608596078813427803624304419402185411764795587370751790600594582004306366352103057506840883919372728815907725498686133313718095246301451699020075706336014468838452716617728874911443628467296216562840788610982239299009285678415577605 (-56859910971907853337/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_6 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3954277224073209475229210158063093848921815099049927087570242176158024973146761229751336923112564141667908204663356170069933189728244866817917904416605396075735531756850663808677479683784395791175935348109799784121671295714991362235402007996174469 (-455440671964125873/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_7 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3825969961962235393443332028808602566369316528612365839465325113843537774483091064522978545410615896197347416376968834581819107239024543843628026211425493457778704392024198576944194957959410298571908501833935684771908755479946412078587952012853383 (-44409700631593023/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_8 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 3071111214965335728388594083817000241155152771066109865538424148438727851498849031001876628180905694926961374548576795055342260988216256633580143894392820451702891061104140535885867242955388527725742440988396391860445406292556501754867489140044293 (-1145414604976830988029/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_50_9 : ReplayLeaf 45 7 := (decodeReplayLeaf 16 1515732382340946964080316363500009384189209338066467681326458512831593698900847033239986527086321850867683068863939318479834831697428753572303859014356515765305043598404332999946216522869247657411551691832405075276451094218445972640927355188118021 (-45489422078131719663/10000000000000000000:ℚ) true)

private def tree_adv350B1Span8_50 : ChartTree 45 7 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_50_0)
          (.leaf leaf_adv350B1Span8_50_1))
        (.leaf leaf_adv350B1Span8_50_2))
      (.split 1 false
        (.leaf leaf_adv350B1Span8_50_3)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_50_4)
          (.leaf leaf_adv350B1Span8_50_5))))
    (.split 1 false
      (.leaf leaf_adv350B1Span8_50_6)
      (.split 1 true
        (.leaf leaf_adv350B1Span8_50_7)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_50_8)
          (.leaf leaf_adv350B1Span8_50_9))))

private theorem support_adv350B1Span8_50 : ∀ j, ((model_adv350B1Span8_50.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_50_0_valid : leaf_adv350B1Span8_50_0.Valid model_adv350B1Span8_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_adv350B1Span8_50_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_1_valid : leaf_adv350B1Span8_50_1.Valid model_adv350B1Span8_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_50_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_2_valid : leaf_adv350B1Span8_50_2.Valid model_adv350B1Span8_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_50_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_3_valid : leaf_adv350B1Span8_50_3.Valid model_adv350B1Span8_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_adv350B1Span8_50_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_4_valid : leaf_adv350B1Span8_50_4.Valid model_adv350B1Span8_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv350B1Span8_50_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_5_valid : leaf_adv350B1Span8_50_5.Valid model_adv350B1Span8_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv350B1Span8_50_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_6_valid : leaf_adv350B1Span8_50_6.Valid model_adv350B1Span8_50 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv350B1Span8_50_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_7_valid : leaf_adv350B1Span8_50_7.Valid model_adv350B1Span8_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350B1Span8_50_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_8_valid : leaf_adv350B1Span8_50_8.Valid model_adv350B1Span8_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B1Span8_50_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_50_9_valid : leaf_adv350B1Span8_50_9.Valid model_adv350B1Span8_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B1Span8_50_9 (by decide +kernel)

private theorem valid_adv350B1Span8_50 : tree_adv350B1Span8_50.Valid model_adv350B1Span8_50 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_50_0_valid,leaf_adv350B1Span8_50_1_valid⟩,leaf_adv350B1Span8_50_2_valid⟩,⟨leaf_adv350B1Span8_50_3_valid,⟨leaf_adv350B1Span8_50_4_valid,leaf_adv350B1Span8_50_5_valid⟩⟩⟩,⟨leaf_adv350B1Span8_50_6_valid,⟨leaf_adv350B1Span8_50_7_valid,⟨leaf_adv350B1Span8_50_8_valid,leaf_adv350B1Span8_50_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_50 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_50.orders model_adv350B1Span8_50.signs := by
    simpa only [model_adv350B1Span8_50,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_50.orders model_adv350B1Span8_50.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_50.orders model_adv350B1Span8_50.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_50.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_48_0_valid
    · exact cap_adv350B1Span8_48_7_valid
    · exact cap_adv350B1Span8_48_4_valid
    · exact cap_adv350B1Span8_48_3_valid
    · exact cap_adv350B1Span8_48_6_valid
    · exact cap_adv350B1Span8_48_8_valid
    · exact cap_adv350B1Span8_48_5_valid
  have hExtra : model_adv350B1Span8_50.extra.eval (chartPoint p X)≤model_adv350B1Span8_50.extra.bound := by
    simp only [model_adv350B1Span8_50,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_50.signs i (model_adv350B1Span8_50.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_50 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_50,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_50 valid_adv350B1Span8_50
private def model_adv350B1Span8_51 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 5588331729944970324953682854237809868993976063119000749933327250162592704751418931747260605493747078295028801615431888279824898574570517657579395661454494408633341726388752406777062840873004994142431577144207270035641005557632836972223600385052921667606431337724659044610764278347876761034089462443162743895840862591329756952643159834286335009554535769267338064801181273192884082232482889937824522677103271044408120755718516114701236540336640006095086205344300403619 j.val
  caps := ![cap_adv350B1Span8_49_2,cap_adv350B1Span8_48_0,cap_adv350B1Span8_48_5,cap_adv350B1Span8_48_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_51_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4111756736764856804212989071737531145326382323030350454626558179299077676568168824262244050164098937123782437574841614432594174495667934181699072045561890187514769259398215680099697930530929293293695816539014446787273959845436473810979547441627392 (-236789326425067959/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_51_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3942498046342871037878587837942575467155561567407939177568061821019431610093696220971994302565278680781781336560506790123651585301486019489177327106485807511376616244517504577851983716370910334636628867253180330551338189139373313718140147257786498 (-7095062270563671/1562500000000000:ℚ) true)
private def leaf_adv350B1Span8_51_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3785507825257167132988793773369931370121347642928690641827660923098928829600942877566230673493686417883315244916777804867603927474605265950252327263613596363774348086583472716584174560193705229865506729646157424698587175577584152582464498828693634 (-436002366151306389/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_51 : ChartTree 18 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B1Span8_51_0)
      (.leaf leaf_adv350B1Span8_51_1))
    (.leaf leaf_adv350B1Span8_51_2)

private theorem support_adv350B1Span8_51 : ∀ j, ((model_adv350B1Span8_51.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_51_0_valid : leaf_adv350B1Span8_51_0.Valid model_adv350B1Span8_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_51_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_51_1_valid : leaf_adv350B1Span8_51_1.Valid model_adv350B1Span8_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_51_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_51_2_valid : leaf_adv350B1Span8_51_2.Valid model_adv350B1Span8_51 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_51) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_51_2 (by decide +kernel)

private theorem valid_adv350B1Span8_51 : tree_adv350B1Span8_51.Valid model_adv350B1Span8_51 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_51_0_valid,leaf_adv350B1Span8_51_1_valid⟩,leaf_adv350B1Span8_51_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_51 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_51.orders model_adv350B1Span8_51.signs := by
    simpa only [model_adv350B1Span8_51,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_51.orders model_adv350B1Span8_51.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_51.orders model_adv350B1Span8_51.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_51.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_49_2_valid
    · exact cap_adv350B1Span8_48_0_valid
    · exact cap_adv350B1Span8_48_5_valid
    · exact cap_adv350B1Span8_48_9_valid
  have hExtra : model_adv350B1Span8_51.extra.eval (chartPoint p X)≤model_adv350B1Span8_51.extra.bound := by
    simp only [model_adv350B1Span8_51,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_51.signs i (model_adv350B1Span8_51.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_51 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_51,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_51 valid_adv350B1Span8_51
private def model_adv350B1Span8_52 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 6078744397075044785155565256365790339251568215248755691007094154971527469680341393401612771958374830410862468071852513840915181543919222166699552586092339665930737114595265505670522044646363302469758998765544925557715346064208358784041352692871698545520655880432500738586321132299270512256034053915741264889334646320740590556054406378320799224103377681826487832317624986433329162000462911819791272229468198595033107115473123791104300140115542794062858888202539764643 j.val
  caps := ![cap_adv350B1Span8_49_2,cap_adv350B1Span8_48_0,cap_adv350B1Span8_48_5,cap_adv350B1Span8_48_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_52_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4126089998445371632293668085520604346772077538068836318806164401987687776386030637294212146433108470753416802374550884391486016070832342947247208626773779027694388671771420419740352594306637951370088802420226072907000816526536802106400760931414272 (-1188073775690178400593/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_52_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3966869560954252242089652538000993464273351420726836247262848918957022768746323677518068798255727766102704256709490340662094193992846476399589155916423382168772495193196778618421827231333742390728154749531020180369990803486272814288289570823557250 (-228445507966449987/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_52_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3951579986188178861305077628675945919656939996385379018519143573439948036194126072838540582668445036874097415513920650388301847621260002078254585969293214616793829199265843182483778369597712194544048990291792225644319779376758704311032757238538370 (-227565009404554569/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_52 : ChartTree 18 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B1Span8_52_0)
      (.leaf leaf_adv350B1Span8_52_1))
    (.leaf leaf_adv350B1Span8_52_2)

private theorem support_adv350B1Span8_52 : ∀ j, ((model_adv350B1Span8_52.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_52_0_valid : leaf_adv350B1Span8_52_0.Valid model_adv350B1Span8_52 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_52) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_52_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_52_1_valid : leaf_adv350B1Span8_52_1.Valid model_adv350B1Span8_52 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_52) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_52_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_52_2_valid : leaf_adv350B1Span8_52_2.Valid model_adv350B1Span8_52 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_52) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_52_2 (by decide +kernel)

private theorem valid_adv350B1Span8_52 : tree_adv350B1Span8_52.Valid model_adv350B1Span8_52 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_52_0_valid,leaf_adv350B1Span8_52_1_valid⟩,leaf_adv350B1Span8_52_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_52 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_52.orders model_adv350B1Span8_52.signs := by
    simpa only [model_adv350B1Span8_52,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_52.orders model_adv350B1Span8_52.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_52.orders model_adv350B1Span8_52.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_52.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_49_2_valid
    · exact cap_adv350B1Span8_48_0_valid
    · exact cap_adv350B1Span8_48_5_valid
    · exact cap_adv350B1Span8_48_9_valid
  have hExtra : model_adv350B1Span8_52.extra.eval (chartPoint p X)≤model_adv350B1Span8_52.extra.bound := by
    simp only [model_adv350B1Span8_52,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_52.signs i (model_adv350B1Span8_52.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_52 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_52,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_52 valid_adv350B1Span8_52

private def model_adv350B1Span8_53 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 19387889775112917985571612967895796029328863484268395757379306693649725308867421929766370549591512714147 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_53_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 2303683275703375865101827689454159490840650994821041195138103336812260283824358452580501344477667016520488015752657730062136018468551229769220065445443108340941295022081 (-58923407812710077/12500000000000000:ℚ) true)

private def tree_adv350B1Span8_53 : ChartTree 4 0 :=
  .leaf leaf_adv350B1Span8_53_0

private theorem support_adv350B1Span8_53 : ∀ j, ((model_adv350B1Span8_53.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_53_0_valid : leaf_adv350B1Span8_53_0.Valid model_adv350B1Span8_53 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_53) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_53_0 (by decide +kernel)

private theorem valid_adv350B1Span8_53 : tree_adv350B1Span8_53.Valid model_adv350B1Span8_53 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_53_0_valid

theorem middlePrimal_replay_adv350B1Span8_53 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_53.orders model_adv350B1Span8_53.signs := by
    simpa only [model_adv350B1Span8_53,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_53.orders model_adv350B1Span8_53.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_53.orders model_adv350B1Span8_53.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_53.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_53.extra.eval (chartPoint p X)≤model_adv350B1Span8_53.extra.bound := by
    simp only [model_adv350B1Span8_53,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_53.signs i (model_adv350B1Span8_53.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_53 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_53,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_53 valid_adv350B1Span8_53

private def model_adv350B1Span8_54 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 250582602192007585490699840257068276550431767286560690103910292227356523166816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_54_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4103950080726769271744680739972819473997342299849141517208186906960528648590487016624640183504232069844448737402105502237530209537318323764333947348212557796119711258900099230306161155933360099148708566857879264588204281088668951016860448443432994 (-29542468442891259/6250000000000000:ℚ) true)

private def tree_adv350B1Span8_54 : ChartTree 3 0 :=
  .leaf leaf_adv350B1Span8_54_0

private theorem support_adv350B1Span8_54 : ∀ j, ((model_adv350B1Span8_54.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_54_0_valid : leaf_adv350B1Span8_54_0.Valid model_adv350B1Span8_54 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_54) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_54_0 (by decide +kernel)

private theorem valid_adv350B1Span8_54 : tree_adv350B1Span8_54.Valid model_adv350B1Span8_54 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_54_0_valid

theorem middlePrimal_replay_adv350B1Span8_54 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_54.orders model_adv350B1Span8_54.signs := by
    simpa only [model_adv350B1Span8_54,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_54.orders model_adv350B1Span8_54.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_54.orders model_adv350B1Span8_54.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_54.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_54.extra.eval (chartPoint p X)≤model_adv350B1Span8_54.extra.bound := by
    simp only [model_adv350B1Span8_54,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_54.signs i (model_adv350B1Span8_54.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_54 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_54,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_54 valid_adv350B1Span8_54
private def model_adv350B1Span8_55 : ChartReplay 64 18 2 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 1449812495364625790293121751611662620958454896136469079505798530511144552014624961792150186917828330998908243426281709095952683074204373600146683583082843800097252357660812966304018583217752664406070661556722839571114945755145673281521772642991167681488871790101242518706823501523549059001343364240513852034382368815250398060631607651057326792526560432833876330037024257861709193851761485419285586356126588554933224888123586911598493316749456419074021202130656754784 j.val
  caps := ![cap_adv350B1Span8_48_4,cap_adv350B1Span8_48_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_55_0 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 4119033728453364523652168397798054926183497738774712864038868810810297999716410537446709138372377565097678124730249846963631252426451272210213152977048196960435587216051727596892036298445241120839042730978894374586577125108513318458913307063681156 (-18976671338042841/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_55_1 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 4086413411143745689784094967342087222769520609894827704253527825848097757580305722705005661544135896053938087031190585012333777485763113558285853913220837477760136921629722252449004126944756376932205041029761269305754399552204897858409434072580352 (-117664920045682737093/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_55_2 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 3286841225442982910616542966009915468141487810702021386346178826909725582844875912554466132078898732572805215941092858875808183852213862987715620041075492315354959420633056576720248447943124005427589155479669676483916436685434526434779367355810049 (-29678533456522263/6250000000000000:ℚ) true)

private def tree_adv350B1Span8_55 : ChartTree 18 2 :=
  .split 2 false
    (.leaf leaf_adv350B1Span8_55_0)
    (.split 0 false
      (.leaf leaf_adv350B1Span8_55_1)
      (.leaf leaf_adv350B1Span8_55_2))

private theorem support_adv350B1Span8_55 : ∀ j, ((model_adv350B1Span8_55.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_55_0_valid : leaf_adv350B1Span8_55_0.Valid model_adv350B1Span8_55 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_55) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv350B1Span8_55_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_55_1_valid : leaf_adv350B1Span8_55_1.Valid model_adv350B1Span8_55 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) leaf_adv350B1Span8_55_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_55_2_valid : leaf_adv350B1Span8_55_2.Valid model_adv350B1Span8_55 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true) leaf_adv350B1Span8_55_2 (by decide +kernel)

private theorem valid_adv350B1Span8_55 : tree_adv350B1Span8_55.Valid model_adv350B1Span8_55 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B1Span8_55_0_valid,⟨leaf_adv350B1Span8_55_1_valid,leaf_adv350B1Span8_55_2_valid⟩⟩

theorem middlePrimal_replay_adv350B1Span8_55 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_55.orders model_adv350B1Span8_55.signs := by
    simpa only [model_adv350B1Span8_55,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_55.orders model_adv350B1Span8_55.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_55.orders model_adv350B1Span8_55.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_55.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_48_4_valid
    · exact cap_adv350B1Span8_48_6_valid
  have hExtra : model_adv350B1Span8_55.extra.eval (chartPoint p X)≤model_adv350B1Span8_55.extra.bound := by
    simp only [model_adv350B1Span8_55,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_55.signs i (model_adv350B1Span8_55.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_55 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_55,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_55 valid_adv350B1Span8_55
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_48 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_49 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_50 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_51 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_52 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_53 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_54 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_55 p ha hb X h

#print axioms solution
