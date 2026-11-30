-- Prove2me | solution 1 for Hlawka350.advB0Span2p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:44:47.645048+00:00
-- url     : https://prove2.me/submissions/01874f42-1c99-4104-85a0-80dcec76cfc3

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
private def cap_adv350B0Span2_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_0_valid : cap_adv350B0Span2_1_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_1_valid : cap_adv350B0Span2_1_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_2_valid : cap_adv350B0Span2_1_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_3_valid : cap_adv350B0Span2_1_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_4_valid : cap_adv350B0Span2_1_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_5_valid : cap_adv350B0Span2_1_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_6_valid : cap_adv350B0Span2_1_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_1_7_valid : cap_adv350B0Span2_1_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_1_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_1 : ChartReplay 64 104 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 18223784683086833017920801129007341061368305985954909315600385532749032410138262122102996001431096129046221362168747037965742975177462425889713722654975094326416909926940590431111252738455975516901268616575513756243520540211804747989163176384016245094801008390962266301872345048565387205845428408278748909146057233135838501361870036642443900475678484455133121139549215510729561289613205024007369159222086511146666464961762593194379148078026931734839415650933592724884701910309750767446938818799338290805056158484374718283347654159076356765299213786574150864386829086700658409762760114987574753200719918437666807805209273855531076356032570228265646937333650004718545065705930516110165270668566568438374115839305423856523326490751019663933671849200675494091408934020642986578910865393921827165505993344819442294447695372775131884389382755524003689624402450048609980925189844845014614961710237257722359043446811964517801244276096049698562090897907013797346613811722120829519591463908498046835350091868905575175850411109194073944416874720897218084532241087349754724915265827048928720776196019197921124011301790248122974247987316777696364448252946416405132516015842455117211730303250377298816637970729239329498628432545721303012267674909561762488111569235918713099815050096793160965209033902884234906895801625371604928037077208436857264368534556158226303937047857094187910903908534505604810836369891959237871032994168941584620589761350440992056278312219957250678514959547579080548742390583812067209784927980135208002298837988632128840297564966320353429528745866962818368019260060826910882415161995297408724181616594579287679230840300774760107676896400684728432634071985470168714762030335452637868302872633794003649480988922135259442000409488108937035459939518606561123207823784203787791798010346241401324548522486603170920924602811374764905419784603551940311386126362867081688177314647611890646473639218443420038557279666230300898471096747228714434740506147875939395324348674288086148375570793861882113629168149902201815043690348021545572833899602106322415611185736364593207128891747001827489656627335640050971345773721285423577356178467245308484669000418645186722441103009625031351992692118724237911317007536402767216324358004467902730531403367641363191260271076659409838742336426811426051533194206590031182943285951449882867782591093817013575933774164331827415837969832869891317344894968942188894073370949290770668249866666752595381189436356370478496946576037692332442218972897704886884566090942339687769730885701602142945789825339936236314399164591089385793209557668832117396015267789900609645178337519840674089931418905063476059893704299796150214941585923116954828302006575463543620297165468610 j.val
  caps := ![cap_adv350B0Span2_1_0,cap_adv350B0Span2_1_1,cap_adv350B0Span2_1_2,cap_adv350B0Span2_1_3,cap_adv350B0Span2_1_4,cap_adv350B0Span2_1_5,cap_adv350B0Span2_1_6,cap_adv350B0Span2_1_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_1_0 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 369381198007736008951171056518511336378622333906742198969296384830771685608245299672848067635938775500615477883468112185412830295035953670779095786426520947286340054416904136006780679672267161215670005461635735055151293883088669166172321125724416 (-579347806245494956431/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_1 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 887722816283387069569283293436532295925665993966718417624373355330053201100328967914040113465437615867460461747760007223731073984806471022531554870931538127925392708013381310161697765048351690861890669522598014575771386516166209938420879912321280 (-285425709040957220343/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_2 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1519373482878338502167829867754689914940804919380089625460413558138736321597706382745605065003979034971170042891183971908900061805371421014691180129579409512181475467639751425612868304450720734665611142640428748801773292032758763648426586945827072 (-2307478250714187041691/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_3 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 343331531701503764665318945719248928201720834423892663168694581507561842499896966043824143086823484805814307504233330445494252974433712102325809061415651786450607480585840655498608023224613729676657687385275539563374139713720552283739792849105025 (-46196863828552023/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_4 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 383904498099587552235813247000100935599615510727842009018135363418895066042905807309429116439572458114749207103856772049588399972049507338335897650640820445944175989821269190083298959245137669252170950771145919525066309484706878254865660794233088 (-115394609642671114353/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_5 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 363276031715012773397692553557746959052720930451847388001202019347719513173638522420249415291119131962398219834800294838448135279123707291705246561395128395274382305824149117451874565908200010740830714642394979540598221705523114410201808657412225 (-1141576444653955339431/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_6 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1162907864888631831315928778936009112163359138264922393711523645586339399650594717457283994123646343215121243667836012348050514397027139068062623863943893713851736136179904087463954347935369895720832813685280703814796796729740579401751663771484416 (-45477070721157393/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_7 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1616665231215782153809463794884389834196554296160336713047172556913154483640283498494673268408733065931190425636764447501250977610042374525190775716556682075046977303222963625294825205858080140249795761071860449466434773567525233176415778649321601 (-44774931578889505053/10000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_8 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1643769537773526787426294791893392304260852992053208809545422791533457301449076621880683809157614435840594255814868844053300569622196783765549467336697016457553700689022015149768220319569056445351684855359750884747035301931499182826798442058187011 (-577376640049534903419/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_9 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 660028095783191214726797125876595817110025865410516502057508603862488005788269705448668245044244161369823535204731258213914902673300155612090646336037712565299149055081829792064829112987339080990220857029599972884590605426434650282307140793237763 (-1132091512466128226253/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_10 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1079916767473617134431446624510322917347175032010530509110944042685728870976258176003361480134203639955528676976056362775919586201137278869076451998966626804360930363726705470459772381341799725432690029610894059807971160139766774454498962375856387 (-1152469033790630293479/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_11 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 809625103772576425134727741800570233495602334037070678738840043110268370795000687650987914286566719068922511334516565318815398187739549466638709280999498477159184002519462677715248808677797473070258552703850791798884557721741411921937100110168323 (-2318863149674554091457/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_12 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 2050575330724260250535762376237278441079044760921624771947683610401674089564895462110801453367089800854966670361731839192926499405232368525585378641395349741332549176703564295559259084919766414919140467558786100386648271959286272456062696391016708 (-572577512502669822573/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_13 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 2107923588854243342923331527914946766599823128699350662463346059291356395303600246672838213944714376836546715135180180877812227197383681546149585454078369256767223281080193897191932430215396945062596978941247039681255107188311512632253093878960388 (-455050851126091230069/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_14 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1253948532023770527168826888596107989020668733290084770501910089963895152337116635123635944434747983575641758377499587376653043734284332197586084891737741339115684979606433771343801084730158924363007288486260373244872311378152451369000271070904580 (-578764113471423278679/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_15 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1387786625590573666932122416202278831464550499713956957665845719495366308329990997261141188324019138177262640346149086761437623635068590381729633017893532197209839699979903477372351048565485174164383265869876446160634918512182524488636325122113796 (-1159904420428350777267/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_16 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1374418220389110652487894864888895949060934702804420588354326687792313241038345261592510066903874798946373024679280453003298680376749400891576929439216120176169643359102131505525749009950485740494079912769548267942064813720705799888103073802977539 (-1151540991630664381827/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_17 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 946401213058073370392964377356006349958901318637744607691141163386069600489032444482524443973650520280988033235216059500037741663687225133263157364526244150472264431122081610834992373789538868850647916851229943661774298807291419999250469468111107 (-72340964801794612911/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_18 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 1383239951389947710248812543280444723946981504444255964598643659868625028573858721873203246159943006102832882908176111636349966282096119104653369098349134796170800688316706932657145387684518022671475978816356825893321785263950483375174446693130500 (-229669440012673574559/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_19 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 612249558382440038987071752893949341505852792502943784777996102235444765876620153914704433575233501360207057380227011202926671856867260221436907160447850581489896157735522715869466425648087067171320758539446121901528615303716989884883144939766020 (-1154592455542804979343/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_20 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 100222419540068768847573805120124004900252335318213465900540263100068982955438369425158564574148935821469832720725811958915504959566177865182439956155909934061034491810664505314958831320498914601216160421893961607837856018796219434779376992395395 (-1114233290607551499/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_21 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 839095513576738190291795715798141297812727913516823927006812754920277767842235141546006284700147786957886133964510877863060930713479329697639674600148821276394666962851632235903966391776994198034091039970525074142790306790638935968165546289283331 (-1153111372232186434497/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_22 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 430375922342975061296753682838315522434593433218970102193760344500727482918949472931473043435343155731547319258366253256512133175253361223942658779212773858838749359917333550504814519813360486106336048207764818533091889847755073899081306453315844 (-2282978343367631679879/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_1_23 : ReplayLeaf 104 8 := (decodeReplayLeaf 16 430375922342975061296747899257728088005159681444061267401048739529303275369834923795333504827242791241038873728807968427902757367087880876599551599107820944588707998097035730132932870871771218685110615450996232777007706935879616187157318339399940 (-1141489151915488266537/250000000000000000000:ℚ) true)

private def tree_adv350B0Span2_1 : ChartTree 104 8 :=
  .split 0 false
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B0Span2_1_0)
          (.split 1 true
            (.leaf leaf_adv350B0Span2_1_1)
            (.leaf leaf_adv350B0Span2_1_2)))
        (.leaf leaf_adv350B0Span2_1_3))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B0Span2_1_4)
          (.leaf leaf_adv350B0Span2_1_5))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_1_6)
          (.leaf leaf_adv350B0Span2_1_7))))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_adv350B0Span2_1_8)
            (.leaf leaf_adv350B0Span2_1_9))
          (.split 1 true
            (.leaf leaf_adv350B0Span2_1_10)
            (.leaf leaf_adv350B0Span2_1_11)))
        (.split 2 false
          (.split 1 false
            (.split 1 true
              (.leaf leaf_adv350B0Span2_1_12)
              (.leaf leaf_adv350B0Span2_1_13))
            (.leaf leaf_adv350B0Span2_1_14))
          (.leaf leaf_adv350B0Span2_1_15)))
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_1_16)
            (.leaf leaf_adv350B0Span2_1_17))
          (.split 2 false
            (.leaf leaf_adv350B0Span2_1_18)
            (.leaf leaf_adv350B0Span2_1_19)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_1_20)
            (.leaf leaf_adv350B0Span2_1_21))
          (.split 2 false
            (.leaf leaf_adv350B0Span2_1_22)
            (.leaf leaf_adv350B0Span2_1_23)))))

private theorem support_adv350B0Span2_1 : ∀ j, ((model_adv350B0Span2_1.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_1_0_valid : leaf_adv350B0Span2_1_0.Valid model_adv350B0Span2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_1_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_1_valid : leaf_adv350B0Span2_1_1.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350B0Span2_1_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_2_valid : leaf_adv350B0Span2_1_2.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv350B0Span2_1_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_3_valid : leaf_adv350B0Span2_1_3.Valid model_adv350B0Span2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B0Span2_1_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_4_valid : leaf_adv350B0Span2_1_4.Valid model_adv350B0Span2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false) leaf_adv350B0Span2_1_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_5_valid : leaf_adv350B0Span2_1_5.Valid model_adv350B0Span2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_1_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_6_valid : leaf_adv350B0Span2_1_6.Valid model_adv350B0Span2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_adv350B0Span2_1_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_7_valid : leaf_adv350B0Span2_1_7.Valid model_adv350B0Span2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv350B0Span2_1_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_8_valid : leaf_adv350B0Span2_1_8.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350B0Span2_1_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_9_valid : leaf_adv350B0Span2_1_9.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350B0Span2_1_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_10_valid : leaf_adv350B0Span2_1_10.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350B0Span2_1_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_11_valid : leaf_adv350B0Span2_1_11.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv350B0Span2_1_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_12_valid : leaf_adv350B0Span2_1_12.Valid model_adv350B0Span2_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B0Span2_1_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_13_valid : leaf_adv350B0Span2_1_13.Valid model_adv350B0Span2_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B0Span2_1_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_14_valid : leaf_adv350B0Span2_1_14.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_1_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_15_valid : leaf_adv350B0Span2_1_15.Valid model_adv350B0Span2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_1_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_16_valid : leaf_adv350B0Span2_1_16.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_1_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_17_valid : leaf_adv350B0Span2_1_17.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_1_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_18_valid : leaf_adv350B0Span2_1_18.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_1_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_19_valid : leaf_adv350B0Span2_1_19.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_1_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_20_valid : leaf_adv350B0Span2_1_20.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_1_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_21_valid : leaf_adv350B0Span2_1_21.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_1_21 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_22_valid : leaf_adv350B0Span2_1_22.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_1_22 (by decide +kernel)
private theorem leaf_adv350B0Span2_1_23_valid : leaf_adv350B0Span2_1_23.Valid model_adv350B0Span2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_1_23 (by decide +kernel)

private theorem valid_adv350B0Span2_1 : tree_adv350B0Span2_1.Valid model_adv350B0Span2_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_1_0_valid,⟨leaf_adv350B0Span2_1_1_valid,leaf_adv350B0Span2_1_2_valid⟩⟩,leaf_adv350B0Span2_1_3_valid⟩,⟨⟨leaf_adv350B0Span2_1_4_valid,leaf_adv350B0Span2_1_5_valid⟩,⟨leaf_adv350B0Span2_1_6_valid,leaf_adv350B0Span2_1_7_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B0Span2_1_8_valid,leaf_adv350B0Span2_1_9_valid⟩,⟨leaf_adv350B0Span2_1_10_valid,leaf_adv350B0Span2_1_11_valid⟩⟩,⟨⟨⟨leaf_adv350B0Span2_1_12_valid,leaf_adv350B0Span2_1_13_valid⟩,leaf_adv350B0Span2_1_14_valid⟩,leaf_adv350B0Span2_1_15_valid⟩⟩,⟨⟨⟨leaf_adv350B0Span2_1_16_valid,leaf_adv350B0Span2_1_17_valid⟩,⟨leaf_adv350B0Span2_1_18_valid,leaf_adv350B0Span2_1_19_valid⟩⟩,⟨⟨leaf_adv350B0Span2_1_20_valid,leaf_adv350B0Span2_1_21_valid⟩,⟨leaf_adv350B0Span2_1_22_valid,leaf_adv350B0Span2_1_23_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_1 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_1.orders model_adv350B0Span2_1.signs := by
    simpa only [model_adv350B0Span2_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_1.orders model_adv350B0Span2_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_1.orders model_adv350B0Span2_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_1.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_1_0_valid
    · exact cap_adv350B0Span2_1_1_valid
    · exact cap_adv350B0Span2_1_2_valid
    · exact cap_adv350B0Span2_1_3_valid
    · exact cap_adv350B0Span2_1_4_valid
    · exact cap_adv350B0Span2_1_5_valid
    · exact cap_adv350B0Span2_1_6_valid
    · exact cap_adv350B0Span2_1_7_valid
  have hExtra : model_adv350B0Span2_1.extra.eval (chartPoint p X)≤model_adv350B0Span2_1.extra.bound := by
    simp only [model_adv350B0Span2_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_1.signs i (model_adv350B0Span2_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_1 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_1 valid_adv350B0Span2_1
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_1 p ha hb X h

#print axioms solution
