-- Prove2me | solution 1 for Hlawka320.advB0Span3p3Region2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:29:04.251751+00:00
-- url     : https://prove2.me/submissions/01375dae-591e-4b02-91da-c8dfd1bcb074

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span3N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227670295896, 10227670295899), (10456929262366, 10456929262369), (10687763661790, 10687763661793),
  (10920160563473, 10920160563476), (11154107332103, 11154107332106), (11389591616807, 11389591616810), (11626601340758, 11626601340761),
  (11865124691313, 11865124691316), (12105150110631, 12105150110634), (12346666286746, 12346666286749), (12589662145081, 12589662145084),
  (12834126840351, 12834126840354), (13080049748858, 13080049748861), (13327420461130, 13327420461133), (13576228774905, 13576228774908),
  (13826464688428, 13826464688431), (14078118394044, 14078118394047), (14331180272075, 14331180272078), (14585640884965, 14585640884968),
  (14841490971669, 14841490971672), (15098721442285, 15098721442288), (15357323372911, 15357323372914), (15617288000712, 15617288000715),
  (15878606719191, 15878606719194), (16141271073649, 16141271073652), (16405272756826, 16405272756829), (16670603604723, 16670603604726),
  (16937255592570, 16937255592573), (17205220830968, 17205220830971), (17474491562169, 17474491562172), (17745060156495, 17745060156498),
  (18016919108899, 18016919108902), (18290061035648, 18290061035651), (18564478671125, 18564478671128), (18840164864756, 18840164864759),
  (19117112578037, 19117112578040), (19395314881677, 19395314881680), (19674764952832, 19674764952835), (19955456072440, 19955456072443),
  (20237381622652, 20237381622655), (20520535084343, 20520535084346), (20804910034711, 20804910034714), (21090500144957, 21090500144960),
  (21377299178043, 21377299178046), (21665300986521, 21665300986524), (21954499510436, 21954499510439), (22244888775291, 22244888775294),
  (22536462890085, 22536462890088), (22829216045408, 22829216045411), (23123142511599, 23123142511602), (23418236636958, 23418236636961),
  (23714492846013, 23714492846016), (24011905637850, 24011905637853), (24310469584477, 24310469584480), (24610179329252, 24610179329255),
  (24911029585349, 24911029585352), (25213015134277, 25213015134280), (25516130824434, 25516130824437), (25820371569707, 25820371569710),
  (26125732348118, 26125732348121), (26432208200497, 26432208200500), (26739794229205, 26739794229208), (27048485596884, 27048485596887),
  (27358277525247, 27358277525250)
]

def supportGridAdverse375BLower320B0Span3N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span3N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span3N64 : supportGridAdverse375BLower320B0Span3N64.Valid (257/177:ℚ) (257/177:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_Hlawka320_advB0Span3p3Region2Part0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_0_valid : cap_Hlawka320_advB0Span3p3Region2Part0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_1_valid : cap_Hlawka320_advB0Span3p3Region2Part0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_2_valid : cap_Hlawka320_advB0Span3p3Region2Part0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_3_valid : cap_Hlawka320_advB0Span3p3Region2Part0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_4_valid : cap_Hlawka320_advB0Span3p3Region2Part0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_5_valid : cap_Hlawka320_advB0Span3p3Region2Part0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_6_valid : cap_Hlawka320_advB0Span3p3Region2Part0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB0Span3p3Region2Part0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB0Span3p3Region2Part0_7_valid : cap_Hlawka320_advB0Span3p3Region2Part0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB0Span3p3Region2Part0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka320_advB0Span3p3Region2Part0 : ChartReplay 64 64 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span3N64 (by decide) (257/177:ℚ) 3083965024249903473037358391621927339209299547232784316032307983427482963153947522046349090671104165913056108056523621233894781877404802007857067256218124806179481147695698194732977567338271634632994205517561524930819459430958126954680436358335984376448664987772702340567957922523019782504608128370991016014036219346734104313088974720844151208613889752681304703097743440859267033553196759661893377468231261807246545618370695494645491531423026721823897991782083646802265010857768541966511070101224660873771905178003692131553950752956006623099692919896251270913158526103740651997297036750559881182621216471025569956581193028994138547852281124302547526105048038729135640510568766683896287687559147736873265852791305084317016701056352546101156033922012749586745061434501316422502285602458212464951502028288050082947420014669925577773778484611783154979422732190403162815950066852569368485695893146443328708602668010008757493972512628274350828147434971501117546166689342849847911357699887622480823321536841200691141529146978403137733895557230479372525618154690057521237808090563574109450842313780417989382282652394556847856756602877733186063198638652782733166241390295826916250928842541776100227748070581593863219655439433712515903361088263182902815448258806125237716447770883394638690066849222800201962710873649606970136227063555766290389623644997134154746806243696289141882887843676558911153814541470179093232518254594131894679576189469954001702185574256656109352716657556560621721489857126653254860403779073506732835250055311555497869488254505092900020635865256726504269734771002617522344240368347884488551678759570944924740182355574029761882809613655267960199 j.val
  caps := ![cap_Hlawka320_advB0Span3p3Region2Part0_0,cap_Hlawka320_advB0Span3p3Region2Part0_1,cap_Hlawka320_advB0Span3p3Region2Part0_2,cap_Hlawka320_advB0Span3p3Region2Part0_3,cap_Hlawka320_advB0Span3p3Region2Part0_4,cap_Hlawka320_advB0Span3p3Region2Part0_5,cap_Hlawka320_advB0Span3p3Region2Part0_6,cap_Hlawka320_advB0Span3p3Region2Part0_7]
  extra := asRow 0 0

private def leaf_Hlawka320_advB0Span3p3Region2Part0_0 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3450503602423655216246538214446187521586427884063814736387471739338404895401545841106452886216476099756397566245944973561207721806541231441328481312376826669862835445294513233589853449250485791399528213318393760814442092792158995127213853816676482 (-993544196751719553/250000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_1 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2616515059307004655809545156669096177839460131921119147426773213087195702371382880034906558072674593040906798109635118452429322839441076593028729094260646330687940173494246292208833410177500191962253859372011691211175711562764174215681211103904000 (-245954182323520914411/62500000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_2 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3317654224325046374234687242476760749757965908865286861920729573146827969502164709700161498619614375067924200044779801333690403528035484564316720005052814309212766004266256873509821335796099786878014902184109076348833630671243656256865749776273537 (-119411413720092789/31250000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_3 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3419887596483607332272558358961977419670667230281465589605994325283769609547856065945025968619358317623656902875084364386694552912798946800483335413263714812853804477939728243885974489202433120130631580536522757104935618251087160603121207120035969 (-1969457150000138881347/500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_4 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3410986318154340139217725369172804786866161497606751561999162100923912503245633496548623528104907994625968093039960025565052945762782351164326210475331460186754422895990219939333946425881063144493360450488769160157050369121024391799819488009859201 (-491082752063162961/125000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_5 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3418883695654419651798934010342744931252509198147492707637085944504988042466225499283701047295869666268877319384689403194018222345713106684460623034764720516104334338879577374909052488529892857026278583830692188399697748968051016700451320817877121 (-393775804698850286073/100000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_6 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 2171696348655649539728619485681908403011008912673381554985339159152699880056091262653853643281938302684114786767175458556740983528920177487336562073938607238630124824405090633734929982481033835016694519212370296887513811940039926238582993084858497 (-492146084916488375061/125000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_7 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 1949737839665201342329709241752203087915703148681304784704353462752972795214912509848018435355238405334441306175257364338508040242766707545911287450655112565382344109565969804064727822723279368449545898122978807271475840191257662666481060205768833 (-1976236438437954433437/500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_8 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3424225139872195678440975445916345636034566516276729757101723213779742976716543557085014126846482040340675597427099198288210666371836812681874611683291207431710227665431079425555403621499078436092574078383698257842155131933634465835535104298430593 (-7887820247686203/2000000000000000:ℚ) true)
private def leaf_Hlawka320_advB0Span3p3Region2Part0_9 : ReplayLeaf 64 8 := (decodeReplayLeaf 16 3428487225300580692804231186632931221296756763521197124971644262928481057679038941037339411805524545131810555269828080602802180192873479804742390571151701279432406919684538163625451019794060226057100263127162148321186133433981417129776072333455489 (-987204763558701698703/250000000000000000000:ℚ) true)

private def tree_Hlawka320_advB0Span3p3Region2Part0 : ChartTree 64 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_0)
        (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_1))
      (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_2))
    (.split 0 true
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_3)
          (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_4))
        (.split 2 true
          (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_5)
          (.split 1 false
            (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_6)
            (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_7))))
      (.split 2 false
        (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_8)
        (.leaf leaf_Hlawka320_advB0Span3p3Region2Part0_9)))

private theorem support_Hlawka320_advB0Span3p3Region2Part0 : ∀ j, ((model_Hlawka320_advB0Span3p3Region2Part0.support j).witness).Valid supportGridAdverse375BLower320B0Span3N64 (257/177:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_0_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_0.Valid model_Hlawka320_advB0Span3p3Region2Part0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_Hlawka320_advB0Span3p3Region2Part0_0 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_1_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_1.Valid model_Hlawka320_advB0Span3p3Region2Part0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_Hlawka320_advB0Span3p3Region2Part0_1 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_2_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_2.Valid model_Hlawka320_advB0Span3p3Region2Part0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka320_advB0Span3p3Region2Part0_2 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_3_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_3.Valid model_Hlawka320_advB0Span3p3Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_Hlawka320_advB0Span3p3Region2Part0_3 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_4_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_4.Valid model_Hlawka320_advB0Span3p3Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_Hlawka320_advB0Span3p3Region2Part0_4 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_5_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_5.Valid model_Hlawka320_advB0Span3p3Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true false) leaf_Hlawka320_advB0Span3p3Region2Part0_5 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_6_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_6.Valid model_Hlawka320_advB0Span3p3Region2Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka320_advB0Span3p3Region2Part0_6 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_7_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_7.Valid model_Hlawka320_advB0Span3p3Region2Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka320_advB0Span3p3Region2Part0_7 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_8_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_8.Valid model_Hlawka320_advB0Span3p3Region2Part0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_Hlawka320_advB0Span3p3Region2Part0_8 (by decide +kernel)
private theorem leaf_Hlawka320_advB0Span3p3Region2Part0_9_valid : leaf_Hlawka320_advB0Span3p3Region2Part0_9.Valid model_Hlawka320_advB0Span3p3Region2Part0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB0Span3p3Region2Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_Hlawka320_advB0Span3p3Region2Part0_9 (by decide +kernel)

private theorem valid_Hlawka320_advB0Span3p3Region2Part0 : tree_Hlawka320_advB0Span3p3Region2Part0.Valid model_Hlawka320_advB0Span3p3Region2Part0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) := by
  exact ⟨⟨⟨leaf_Hlawka320_advB0Span3p3Region2Part0_0_valid,leaf_Hlawka320_advB0Span3p3Region2Part0_1_valid⟩,leaf_Hlawka320_advB0Span3p3Region2Part0_2_valid⟩,⟨⟨⟨leaf_Hlawka320_advB0Span3p3Region2Part0_3_valid,leaf_Hlawka320_advB0Span3p3Region2Part0_4_valid⟩,⟨leaf_Hlawka320_advB0Span3p3Region2Part0_5_valid,⟨leaf_Hlawka320_advB0Span3p3Region2Part0_6_valid,leaf_Hlawka320_advB0Span3p3Region2Part0_7_valid⟩⟩⟩,⟨leaf_Hlawka320_advB0Span3p3Region2Part0_8_valid,leaf_Hlawka320_advB0Span3p3Region2Part0_9_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka320_advB0Span3p3Region2Part0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,true]])  (hRegion : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,true]]) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka320_advB0Span3p3Region2Part0.orders model_Hlawka320_advB0Span3p3Region2Part0.signs := by
    simpa only [model_Hlawka320_advB0Span3p3Region2Part0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka320_advB0Span3p3Region2Part0.orders model_Hlawka320_advB0Span3p3Region2Part0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka320_advB0Span3p3Region2Part0.orders model_Hlawka320_advB0Span3p3Region2Part0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka320_advB0Span3p3Region2Part0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_0_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_1_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_2_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_3_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_4_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_5_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_6_valid
    · exact cap_Hlawka320_advB0Span3p3Region2Part0_7_valid
  have hExtra : model_Hlawka320_advB0Span3p3Region2Part0.extra.eval (chartPoint p X)≤model_Hlawka320_advB0Span3p3Region2Part0.extra.bound := by
    simp only [model_Hlawka320_advB0Span3p3Region2Part0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka320_advB0Span3p3Region2Part0.signs i (model_Hlawka320_advB0Span3p3Region2Part0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka320_advB0Span3p3Region2Part0 p (16/5 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridAdverse375BLower320B0Span3N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span3N64,support_Hlawka320_advB0Span3p3Region2Part0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_Hlawka320_advB0Span3p3Region2Part0] using hRegion) tree_Hlawka320_advB0Span3p3Region2Part0 valid_Hlawka320_advB0Span3p3Region2Part0

end HlawkaSchatten.DiagonalCutoff4
end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,true]]) (hRegion : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,true]]) : False := by
  exact middlePrimal_replay_Hlawka320_advB0Span3p3Region2Part0 p ha hb X hFrame hRegion
#print axioms solution
