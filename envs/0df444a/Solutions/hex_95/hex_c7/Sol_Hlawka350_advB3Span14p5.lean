-- Prove2me | solution 1 for Hlawka350.advB3Span14p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:22.153083+00:00
-- url     : https://prove2.me/submissions/760a97cd-e054-40f9-b5be-538fab49ba17

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_5_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_0_valid : cap_adv350B3Span14_5_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_1_valid : cap_adv350B3Span14_5_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(7794571/100000000:ℚ),(21583/3125000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_2_valid : cap_adv350B3Span14_5_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_2) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_3_valid : cap_adv350B3Span14_5_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_4_valid : cap_adv350B3Span14_5_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_5_valid : cap_adv350B3Span14_5_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_6_valid : cap_adv350B3Span14_5_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_7_valid : cap_adv350B3Span14_5_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_7) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_8_valid : cap_adv350B3Span14_5_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_8) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_9_valid : cap_adv350B3Span14_5_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_9) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_5_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_5_10_valid : cap_adv350B3Span14_5_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_5_10) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_5 : ChartReplay 64 119 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 375026507696689664879072080759665961060247764334276359758691108495740392875509301098527342531191331323503698989729644760954575748956404643116299651252870016207649665929268909797733824903924690380157104620559881946221227451417170585679451442786535297236086716541236895488369462284166435425724147573239379133343131815245972657303289548616694022173470320076736451863881437198220997405907507460773908583758993531244741909214651431788306507977494425085403519502005213229176260338700795722193606240907521697577221676495980925779996885609336742818492194638379582745351056966513066200233979366597492390080190031445824846072352290365846963011823978668580034804848884431251670888288576611860090244060584223766897589820882917417086251225821386761527056590075841282141978953377709695132962944524323648110260393947150020989131941871575254272915920049524565506408585970581347552471590562770831262633030050066122829325973807664095151306224577917237097738758953926540693166940220445396001575897717856355932775943402270045793842568031627998661011204191670755141731329290940369342601992904264285650225394297093909117317414467637983616858503635907089542000449015529093934243928967518365421399258211864762250100741423065279781209855631300009747175653525292377006302182642732064163425595735719383343543654803138815325934639692487420982330458966828114558396103880347609916889827779635280700530457297522659809083152024893731516085453244902312846067362390073968097372264189635728961780669096063590112540960174406189428697131544183980286649369216908247210626349856991189457280629937446163268458899507360129753112557773012514461294689296351266639890068971091470420695623629043085800588559846015339163053498586696346093514761973512407263336227455115495940883475510821290911415974976024612775616856910985618562960181377712333615418934794346305943132432931748960564694995453014214567256693844609327418202199750870498674968373352045656347644341793750608717853908507634257656760424777601832301129693596562812255953409348516312146217972077991712898075335824731048578910860019165669673209222928516427960656340900153898575678865403291844204817271269360037599155347883628642391973858846730409878376218597277406083150598676096062504048366453170461657091706964660600270920634299840661719798224227590780266092406698287166142173693972035640279484906867484014072804564731871678280371768031548925810274509238946745465215296199922760158236325252978714744009965459272469053966616538868558077145033418255256111432393491786847204217789991669141585456657194370696314106893028437944643696191549843908206812137935403248561016874599453907898197592237485757022854633563762664142645252416953144616608780864352710218447453720549622174876321349125503840293082675945889476274433290963340232239975583800907227074384200180107039497321617120577094590100713504616758928467135749066250213284469668700547900908480049115743989537404311295429089788285741930370415393796983891562324962979383760553706211038577097675942468712678945912960642917714120168225746869066806548340096107307752950960171770845631420468070235500091600069621398129192034023 j.val
  caps := ![cap_adv350B3Span14_5_0,cap_adv350B3Span14_5_1,cap_adv350B3Span14_5_2,cap_adv350B3Span14_5_3,cap_adv350B3Span14_5_4,cap_adv350B3Span14_5_5,cap_adv350B3Span14_5_6,cap_adv350B3Span14_5_7,cap_adv350B3Span14_5_8,cap_adv350B3Span14_5_9,cap_adv350B3Span14_5_10]
  extra := asRow 0 0

private def leaf_adv350B3Span14_5_0 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4319219711692303315374081308890707507150439467278488113998262642815658205143924637589144354475031210122846055928061786047808465317440139129323514239819518130853271936450343921756317664481935368354618040566888023971581682484778333460061983991169280 (-1243683888013815680931/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_1 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4305084406690264693464875801669143227817060295758644620867308209073353442225895066573900550698907126929415588406503684611058743973085636275905819421774524546606514720067702242356867023231297959150529540748986018252249846455543650500026228187627776 (-619806851929524960747/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_2 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4315288370198561399792470884440770644813230717336166028727336607462838464335465694184814851546728070036863491555317714948416102766871716293796012314666827835711687011942195773646328307786063862191486397121889395874353192173549448044013108956668032 (-621275938046211842673/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_3 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4285905816693938980886184076756762926941489199674899141122032683226286147438345225608310959366694522997557846414083194514238566036766501122059555909644982228854614220000055379284673627792005098891768446369209676338155410849114349834926314781966595 (-154261426258160590341/31250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_4 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4295960062440673015988106939571533553430912234711888807601791076454588318415605756986139127075145610887219859704604821419245341931218793933886987027032164847083148844160365273046446154780990934013172177627334299035208806172662186686241583051010178 (-309246613866541918347/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_5 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 3909834282751712406978196360934978586278608401826267786967252573388063668786773591800586948513027709640686377234193398738981619664492331659545358857310690337838280959871456232211321336073005344868926527384668294873065311190153444851395107612033281 (-1125804699324338559/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_6 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 3559451665116126921896002509304791464539780743340733003893736173632245288176839495299938927477717902268926254491853604184896769738951990216584685006788789316251989299376028246669130432737844182257199097978988307384417301290954738397572591098863745 (-2049829815790147539/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_7 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4116319586109868536814992791599515549002428492340573168977041708230379138983324141532451338231601513072386548497335675334982681768526109729414700497361963926436700986072167423300918273784293289053932170864609113080788147193143554410363383309697281 (-1185260471486711037/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_8 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4242879984721016882611662699663619986207797225566076251697606929793841722356199232340757229020667662727147265387057429126160953895987411234288222094934488532578686084194628671845570698091382342091373836524488165415864891557264852591207311327924353 (-1221702466033542887427/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_9 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4322507199089301023552135486682309543898847090201092245184613530442805025302116453453296193476825922492632663641805386498146010342716406514912114981907745063286907034951806790729784916953319514043854358619503726944120477988085784344135035259273345 (-311157618865851816009/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_10 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4064651746962620509615447203725216181308734915612206762762750534545636359059151030900433055728187009394573060956201986968399098273006676132563036179746131972131295328327266052726868917059710743769389892044515361706732723627014994544274921182507137 (-600905769065802129/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_11 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 3690325175094230027051865185227590953431095061877600785528522908441897002555789538087749806620918278966704534731778965121639843271662960409895212933363962183206647646159855899257853867106502639798662746738197784628321219139123864857383546807210113 (-2393275224922229163/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_12 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4288016034886495051575396322134942277043815089172150566679249573834626419026688835591590380590355852851476723295850560945020810899389665175862844635102750176246289452121065483581400964016888147049030248223522923044422457141808986978611947696251008 (-2469398099999198079/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_13 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4139833844115723655861041897678051518150285985113625409017635094961603008218367708849971104700398548585475673782199836545146369716036458874279671624338305207970642285859837084354530246380406828285457690950024911017602550911235169095728237394821381 (-47681247775240587/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_14 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 3962218490652661373718398463523704629713217530049734732027732695507023183139746963030714366702305098631052387582688358687075935044561404326530885587481260312147252647247131744003770696947833998825145288704497254714992476413715840349742299552973065 (-2406109987784805819/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_15 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 3555133630879140174028227408095426033705975654097210228084256420471856794917144584227934296202601244382505391160708049813027701127014296726099775076581546894378596976390695694128457633162500927069706538659463917463378913521095355696768573996826889 (-1194435793677996837/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_16 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 4036005279738752656043702938429748393113539055425938380128356052999825502437962642651837919230992008973477362313182146595772712545958156755256717869886963150359787211490419947326782472651587021405710169425926303080069073443497584481263647390728453 (-1237599861027219675819/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_17 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 3058105617471041440314775387886509593790032171999733967214172610945801540359503358936658714074243541633306392139084893835383532692907217258330565913597503886100774341595319393650825978461866812216899301600115180822587959926439985066802171817976069 (-1239070467233296588293/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_18 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 2655443891302618218204105057527710119985873622173000705768030607263595927026858745518827878212409094676043340584795249947860726292658880283386323553127596709728910138730416771298226523108552990314260069570277476918611885510469997910880699596439817 (-613563964748955045021/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_5_19 : ReplayLeaf 119 11 := (decodeReplayLeaf 16 2429889525294582590525931668254342197422129413719665506583882229079632034836323207004785395988123273312516502020677587592973973673040961445272842700024548897795936495939986277294131434066070926372976148572239521699142400908662899936707616633815305 (-613162764620952261237/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_5 : ChartTree 119 11 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv350B3Span14_5_0)
                      (.leaf leaf_adv350B3Span14_5_1))
                    (.leaf leaf_adv350B3Span14_5_2))
                  (.leaf leaf_adv350B3Span14_5_3))
                (.leaf leaf_adv350B3Span14_5_4))
              (.leaf leaf_adv350B3Span14_5_5))
            (.leaf leaf_adv350B3Span14_5_6))
          (.leaf leaf_adv350B3Span14_5_7))
        (.leaf leaf_adv350B3Span14_5_8))
      (.split 1 true
        (.leaf leaf_adv350B3Span14_5_9)
        (.split 0 true
          (.leaf leaf_adv350B3Span14_5_10)
          (.leaf leaf_adv350B3Span14_5_11))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B3Span14_5_12)
          (.leaf leaf_adv350B3Span14_5_13))
        (.split 1 true
          (.leaf leaf_adv350B3Span14_5_14)
          (.leaf leaf_adv350B3Span14_5_15)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B3Span14_5_16)
          (.leaf leaf_adv350B3Span14_5_17))
        (.split 1 true
          (.leaf leaf_adv350B3Span14_5_18)
          (.leaf leaf_adv350B3Span14_5_19))))

private theorem support_adv350B3Span14_5 : ∀ j, ((model_adv350B3Span14_5.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_5_0_valid : leaf_adv350B3Span14_5_0.Valid model_adv350B3Span14_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B3Span14_5_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_1_valid : leaf_adv350B3Span14_5_1.Valid model_adv350B3Span14_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B3Span14_5_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_2_valid : leaf_adv350B3Span14_5_2.Valid model_adv350B3Span14_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_5_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_3_valid : leaf_adv350B3Span14_5_3.Valid model_adv350B3Span14_5 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_5_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_4_valid : leaf_adv350B3Span14_5_4.Valid model_adv350B3Span14_5 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv350B3Span14_5_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_5_valid : leaf_adv350B3Span14_5_5.Valid model_adv350B3Span14_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_5_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_6_valid : leaf_adv350B3Span14_5_6.Valid model_adv350B3Span14_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_5_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_7_valid : leaf_adv350B3Span14_5_7.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_5_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_8_valid : leaf_adv350B3Span14_5_8.Valid model_adv350B3Span14_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_5_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_9_valid : leaf_adv350B3Span14_5_9.Valid model_adv350B3Span14_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B3Span14_5_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_10_valid : leaf_adv350B3Span14_5_10.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv350B3Span14_5_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_11_valid : leaf_adv350B3Span14_5_11.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350B3Span14_5_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_12_valid : leaf_adv350B3Span14_5_12.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B3Span14_5_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_13_valid : leaf_adv350B3Span14_5_13.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_5_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_14_valid : leaf_adv350B3Span14_5_14.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_adv350B3Span14_5_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_15_valid : leaf_adv350B3Span14_5_15.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_adv350B3Span14_5_15 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_16_valid : leaf_adv350B3Span14_5_16.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv350B3Span14_5_16 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_17_valid : leaf_adv350B3Span14_5_17.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_5_17 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_18_valid : leaf_adv350B3Span14_5_18.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv350B3Span14_5_18 (by decide +kernel)
private theorem leaf_adv350B3Span14_5_19_valid : leaf_adv350B3Span14_5_19.Valid model_adv350B3Span14_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv350B3Span14_5_19 (by decide +kernel)

private theorem valid_adv350B3Span14_5 : tree_adv350B3Span14_5.Valid model_adv350B3Span14_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_5_0_valid,leaf_adv350B3Span14_5_1_valid⟩,leaf_adv350B3Span14_5_2_valid⟩,leaf_adv350B3Span14_5_3_valid⟩,leaf_adv350B3Span14_5_4_valid⟩,leaf_adv350B3Span14_5_5_valid⟩,leaf_adv350B3Span14_5_6_valid⟩,leaf_adv350B3Span14_5_7_valid⟩,leaf_adv350B3Span14_5_8_valid⟩,⟨leaf_adv350B3Span14_5_9_valid,⟨leaf_adv350B3Span14_5_10_valid,leaf_adv350B3Span14_5_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B3Span14_5_12_valid,leaf_adv350B3Span14_5_13_valid⟩,⟨leaf_adv350B3Span14_5_14_valid,leaf_adv350B3Span14_5_15_valid⟩⟩,⟨⟨leaf_adv350B3Span14_5_16_valid,leaf_adv350B3Span14_5_17_valid⟩,⟨leaf_adv350B3Span14_5_18_valid,leaf_adv350B3Span14_5_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_5 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_5.orders model_adv350B3Span14_5.signs := by
    simpa only [model_adv350B3Span14_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_5.orders model_adv350B3Span14_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_5.orders model_adv350B3Span14_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_5.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_5_0_valid
    · exact cap_adv350B3Span14_5_1_valid
    · exact cap_adv350B3Span14_5_2_valid
    · exact cap_adv350B3Span14_5_3_valid
    · exact cap_adv350B3Span14_5_4_valid
    · exact cap_adv350B3Span14_5_5_valid
    · exact cap_adv350B3Span14_5_6_valid
    · exact cap_adv350B3Span14_5_7_valid
    · exact cap_adv350B3Span14_5_8_valid
    · exact cap_adv350B3Span14_5_9_valid
    · exact cap_adv350B3Span14_5_10_valid
  have hExtra : model_adv350B3Span14_5.extra.eval (chartPoint p X)≤model_adv350B3Span14_5.extra.bound := by
    simp only [model_adv350B3Span14_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_5.signs i (model_adv350B3Span14_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_5 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_5 valid_adv350B3Span14_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_5 p ha hb X h

#print axioms solution
