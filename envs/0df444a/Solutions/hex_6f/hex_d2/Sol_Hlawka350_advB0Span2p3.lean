-- Prove2me | solution 1 for Hlawka350.advB0Span2p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:44:55.635225+00:00
-- url     : https://prove2.me/submissions/3836b4aa-4dbb-48e1-aba5-d96ce79ff0b3

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350B0Span2_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_0_valid : cap_adv350B0Span2_3_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_1_valid : cap_adv350B0Span2_3_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_2_valid : cap_adv350B0Span2_3_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_3_valid : cap_adv350B0Span2_3_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_4_valid : cap_adv350B0Span2_3_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_5_valid : cap_adv350B0Span2_3_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_6_valid : cap_adv350B0Span2_3_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_3_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_3_7_valid : cap_adv350B0Span2_3_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_3_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_3 : ChartReplay 64 113 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 1423168300343514717405584994575495377693347798140165249490525664793362942948750088952031681990039100041827303080908104577499153140122786428551735650029720851322252675046827160517960873587971029848441827371334074259689760379078136726130852160836991651016136270272021577621148063042421444659497290278478211989109018565295609745780758341833139286890135240443972142588468713077914027771598704472182093351413689565830111459629612987634311495862972310334305644712500595729288199655817409439275603089206743571437409493177467752364508489769894774201094341689882975468230780102953883770469419413893135728572905846694549620680299412440967308955364915800496125772001863307987643603522137297228111323160939167351423796525277960178878284134554860033222779596299769842539350354687517522514687580300492876236901986249204703407577784515006102322787859965088887463475806186343291540697209441734350618141620360072977630625113037037911113078449792306064392400457101620895944237455093801881175559679337703167007536154716514407299331794832402726624930843405852494973622197883035754338026380056749233143421165321595217707041748010292776339329144897258657181415305900001054544345332673206316170962732479440457878600369642450536946832053800846475597054105454801534639729663409471856380915514795654810406709033146842929476503791397741060097368562586634553918150907608057008204359578310326104670642627567904815122181238705781737895820212797247722983623590954832821207950523419148785966540819823328746466504427529923128017953344247896982068209152481969252777993700514396582680216818804990289078163709801372994145577765927417661211937845800423369548563041923313855360370336221675229141486286737936683469562443931833731410574820824206580580368604568848841037162598687361441146807547247048726522583879244053115494155785110619666388268171554091771192115722079081570569650973497672600230442772019581832699072990268261466754202561732355757728822701432573140825820676011778870005750167708564747493304120974706043424890281696468465367910389277783855928031205692951797284601525056247338523771611843098702320505101559635737359322343292257466477242595213283033340278942893239982951426320232902593048302011147570379563972004399918966105307708707862512576915303396210984369616380689632152446680849810715016319052343875114629036619064490697541691214912391441252126927689288428080306442300947036304724678228752597351428529458575481460391034402466573373755431446705502652347737483763625063982663061062905019055691069337392259261456277108422348175593311572126410899896660942962131766031855837686293002974133453166329391043546090197775050877020009147936771728703185172832300098347465636243477569954360747280784081138942691038406378721360624204171200106667806729920348472388822458390074596515992383252836312659458218072952256655304596282372121655104304647919190507612406319443880405350586311429287490493532545702465706137834174022325676212009741798066137565243590407842136 j.val
  caps := ![cap_adv350B0Span2_3_0,cap_adv350B0Span2_3_1,cap_adv350B0Span2_3_2,cap_adv350B0Span2_3_3,cap_adv350B0Span2_3_4,cap_adv350B0Span2_3_5,cap_adv350B0Span2_3_6,cap_adv350B0Span2_3_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_3_0 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 303272731728831550199772910734745024574884256910781913537883515326044818988615686446532660295360682204478125633511550851655608850226304145114586384191644569645074228938329628126240502496101269348550575740712200524233677897679885593108145897570560 (-1121151617126744429589/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_1 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1790476925242719586819536155324921120008867908265381293715512387049505911018948943785283742982072763509325266943660148809242431024679852235443310455287848031388982129054312059270914278156558312171164338707726423345292363760225282594665675947098242 (-569133459564381510039/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_2 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1688140459329762920616277732310185972294884579508328546758346945821997395495102500746478975211669721279648074276003556411034998008805435021291258952900758328536037854026346349931306733199916787256379056625790780449748815103653123891206663624855681 (-1123626915696680761893/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_3 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1075106732749823964029008097213883534215166488492072438475193824422790282066894034000092982584722656086343626182546260925885619305201950964176827557272848796109751340430768902981345188714362261968762370107165205903059657924640553715086827988902018 (-579663493299305103573/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_4 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 2191994435762620133017023399843796529579952966270926212634315279041529102873623517062001990643577544277965241870580384801061854972867784976206233614160971815869579401988187882182415794135391864282078531755060629674924180316216093580422863917871233 (-8812359083427453/2000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_5 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1249539984700244731800207637317980731497284514925740957821297564072089080995693110038840424229437174283652340171723863074893918749510819408854214800150197593160397997832301567759589791315165716488297238062935085339311152033876119505976536967090306 (-1157388490233916745883/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_6 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1308402272810462603047883852289390398469385150057428820613117189732523339608281135731220209937429993755785227651952126356552829339111136085272902291855860298748729660286208912597523630988106556070359125041631577025536064367533329411001515708150016 (-115122935486443576533/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_7 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1558660929025170369964365644887826157921838274745304068300098673194930684077975469381286319682788567768825976199571186553456959715066114793939161985566411432193792425943255053331125392380153146710206033528238694339399329369792600498526612036219009 (-141575413596831739521/31250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_8 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 486635731304516026175720783369518941111498495575135832390103751694704038998572516007946871563738822632115056681146441938995261905345441623896412464467487728554419298140382699180673042104101373248066212104402361537321177359894390311937077532721408 (-1147806272078089250121/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_9 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1172539160563642591327162260317863757251812020641810136768535442704943930268320975275361460176579614215529604637612764079755334199951705871943264484810892709835659190137257134606498650056102218916807600254416024918699346213565992895627597107241216 (-1159325845327356769569/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_10 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 581924262243506346510818817598657106599009306174160085211441214829145225128356634802827111449556485845881444983471590562952397756353460515854649414790496286078896132203586674275297062528120266519097273416492335779025150928745850889991306723291265 (-571066271080671614001/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_11 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 671048370120888448511274004624987142893365852175016016536514305198999109053735267938354881610279821409741388165093190607158047981588597859948804786230420397304125942765659753377982998912952025965612890396802169672463681292682513863244532151242882 (-1152028174433936031723/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_12 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1694425766199899771448617406988523062108783338505368651849455133638205149985284092717474337248091534103292991072053521975775994345985930373552889294279390776663518272902131336861840807633686275828422348994981321150651154672941369834226540782473474 (-35595524952739582101/7812500000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_13 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 863307620968084076249026364990562280682229676021462807769038130683980791955864503300223334608892462316789823481283955184233381855224207633744804236048998994863118416719538557284383579036655950555263954499740530428257804716637776789766591061942530 (-14468813390546489301/3125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_14 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 2851310225394825345517572143105799725811565389565451885814858684639889285770446531877048892052984265809419279039593208156521716139521254457875672440836678019627572719290947122894481712384388777262171389197583565961095854284682152650145171103645958 (-1133409153074212163997/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_15 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 2094988865060231500684536035566045001389877742014419837224387412541512290611859990361195375753938369713140910118671835630933041171508686192172186184201584675001583962010384036709713259038834244053686067887484117766250242619976704824014585151455494 (-564976955650496419227/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_16 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 496905515408405773178274539415042761301282576619986818938796244893105167855335949428653251203383998876238012492725003586542651364994764485011474793256407223406964445738093745434880095216637415803052283948487465017224812557273165923073208138998018 (-578470452108694456497/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_17 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 499685087643523975604890539534031876799582647187670361894982420213373158283018562650723761513486186206274076461993253520918895513951139197799900032876914476239633009546898320148110221950808364232689054979882086506209944678537518586559224463425794 (-18114656435039819511/3906250000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_18 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 912592764973627031964067883110071016111543850864589782570164382476812801058013351158946470836193687724347704587919057195058094681342987776501032376796840098932997941983976525972861739135395986022840948264234475781394930289068928978014922474479878 (-289336553299495406931/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_19 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 1244761675138870568916006830327351916396533955243689969322232025871215850810462850896951592981909544417812749134046508013288860758931095875648174352872195235468146882967135755118573685548141750981498018981156538677403543994136653593551963583078662 (-57477771063495292719/12500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_20 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 655845687917892750873955688178224393577346811429672966164429952860470824014619993663396548826534132518325106498265413271194735507727509508505869424028853141429897527091270324446227216368344377623833549990650391388010631770548809346633742340899078 (-579811751711962668897/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_3_21 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 573158792614446466940027683736230658999924807126812646634932941405403414837663562208122716239876501986419418076099572706306745594315662522096541698844839263962490955438064009546063221734626995446346209022191717586345881253816182822776294263787782 (-2317500164344113782307/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_3 : ChartTree 113 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_3_0)
            (.leaf leaf_adv350B0Span2_3_1))
          (.leaf leaf_adv350B0Span2_3_2))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_3_3)
          (.leaf leaf_adv350B0Span2_3_4)))
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv350B0Span2_3_5)
            (.leaf leaf_adv350B0Span2_3_6))
          (.leaf leaf_adv350B0Span2_3_7))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_3_8)
            (.leaf leaf_adv350B0Span2_3_9))
          (.leaf leaf_adv350B0Span2_3_10))))
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_adv350B0Span2_3_11)
            (.leaf leaf_adv350B0Span2_3_12))
          (.leaf leaf_adv350B0Span2_3_13))
        (.split 2 true
          (.leaf leaf_adv350B0Span2_3_14)
          (.leaf leaf_adv350B0Span2_3_15)))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv350B0Span2_3_16)
          (.leaf leaf_adv350B0Span2_3_17))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_3_18)
            (.leaf leaf_adv350B0Span2_3_19))
          (.split 1 true
            (.leaf leaf_adv350B0Span2_3_20)
            (.leaf leaf_adv350B0Span2_3_21)))))

private theorem support_adv350B0Span2_3 : ∀ j, ((model_adv350B0Span2_3.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_3_0_valid : leaf_adv350B0Span2_3_0.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_3_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_1_valid : leaf_adv350B0Span2_3_1.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_3_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_2_valid : leaf_adv350B0Span2_3_2.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_3_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_3_valid : leaf_adv350B0Span2_3_3.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_adv350B0Span2_3_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_4_valid : leaf_adv350B0Span2_3_4.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_adv350B0Span2_3_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_5_valid : leaf_adv350B0Span2_3_5.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_adv350B0Span2_3_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_6_valid : leaf_adv350B0Span2_3_6.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_3_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_7_valid : leaf_adv350B0Span2_3_7.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv350B0Span2_3_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_8_valid : leaf_adv350B0Span2_3_8.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_3_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_9_valid : leaf_adv350B0Span2_3_9.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_3_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_10_valid : leaf_adv350B0Span2_3_10.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B0Span2_3_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_11_valid : leaf_adv350B0Span2_3_11.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_adv350B0Span2_3_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_12_valid : leaf_adv350B0Span2_3_12.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_3_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_13_valid : leaf_adv350B0Span2_3_13.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_3_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_14_valid : leaf_adv350B0Span2_3_14.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_adv350B0Span2_3_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_15_valid : leaf_adv350B0Span2_3_15.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv350B0Span2_3_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_16_valid : leaf_adv350B0Span2_3_16.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_adv350B0Span2_3_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_17_valid : leaf_adv350B0Span2_3_17.Valid model_adv350B0Span2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_adv350B0Span2_3_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_18_valid : leaf_adv350B0Span2_3_18.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_adv350B0Span2_3_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_19_valid : leaf_adv350B0Span2_3_19.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_3_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_20_valid : leaf_adv350B0Span2_3_20.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false) leaf_adv350B0Span2_3_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_3_21_valid : leaf_adv350B0Span2_3_21.Valid model_adv350B0Span2_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_adv350B0Span2_3_21 (by decide +kernel)

private theorem valid_adv350B0Span2_3 : tree_adv350B0Span2_3.Valid model_adv350B0Span2_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B0Span2_3_0_valid,leaf_adv350B0Span2_3_1_valid⟩,leaf_adv350B0Span2_3_2_valid⟩,⟨leaf_adv350B0Span2_3_3_valid,leaf_adv350B0Span2_3_4_valid⟩⟩,⟨⟨⟨leaf_adv350B0Span2_3_5_valid,leaf_adv350B0Span2_3_6_valid⟩,leaf_adv350B0Span2_3_7_valid⟩,⟨⟨leaf_adv350B0Span2_3_8_valid,leaf_adv350B0Span2_3_9_valid⟩,leaf_adv350B0Span2_3_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B0Span2_3_11_valid,leaf_adv350B0Span2_3_12_valid⟩,leaf_adv350B0Span2_3_13_valid⟩,⟨leaf_adv350B0Span2_3_14_valid,leaf_adv350B0Span2_3_15_valid⟩⟩,⟨⟨leaf_adv350B0Span2_3_16_valid,leaf_adv350B0Span2_3_17_valid⟩,⟨⟨leaf_adv350B0Span2_3_18_valid,leaf_adv350B0Span2_3_19_valid⟩,⟨leaf_adv350B0Span2_3_20_valid,leaf_adv350B0Span2_3_21_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_3 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_3.orders model_adv350B0Span2_3.signs := by
    simpa only [model_adv350B0Span2_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_3.orders model_adv350B0Span2_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_3.orders model_adv350B0Span2_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_3.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_3_0_valid
    · exact cap_adv350B0Span2_3_1_valid
    · exact cap_adv350B0Span2_3_2_valid
    · exact cap_adv350B0Span2_3_3_valid
    · exact cap_adv350B0Span2_3_4_valid
    · exact cap_adv350B0Span2_3_5_valid
    · exact cap_adv350B0Span2_3_6_valid
    · exact cap_adv350B0Span2_3_7_valid
  have hExtra : model_adv350B0Span2_3.extra.eval (chartPoint p X)≤model_adv350B0Span2_3.extra.bound := by
    simp only [model_adv350B0Span2_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_3.signs i (model_adv350B0Span2_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_3 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_3 valid_adv350B0Span2_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_3 p ha hb X h

#print axioms solution
