-- Prove2me | solution 1 for Hlawka350.advB3Span14p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:34.967452+00:00
-- url     : https://prove2.me/submissions/65b2ee36-86ca-420f-bd5c-9e0a2cee97cb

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
private def cap_adv350B3Span14_10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_0_valid : cap_adv350B3Span14_10_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_1_valid : cap_adv350B3Span14_10_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_2_valid : cap_adv350B3Span14_10_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(7794571/100000000:ℚ),(21583/3125000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_3_valid : cap_adv350B3Span14_10_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_3) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_4_valid : cap_adv350B3Span14_10_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_5_valid : cap_adv350B3Span14_10_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_6_valid : cap_adv350B3Span14_10_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_6) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_7_valid : cap_adv350B3Span14_10_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_8_valid : cap_adv350B3Span14_10_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_8) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_9_valid : cap_adv350B3Span14_10_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_10_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_10_10_valid : cap_adv350B3Span14_10_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_10_10) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_10 : ChartReplay 64 60 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 91059704681886884719716428727484236430803951790354325629963790567352419199678490718634593226526640829080777686458086213218416383153127688659779735525228010758165634519856530140317691464302908223143364770189720556283551566350974381643336186962885164354425265080791818652262758066861965827444193802098079412300632883125447617350683281822669857513583667601202753876210181800006167533096753220363111996258335519903555786255716288243274772490876195585226820267210513514512017052697650276981558792811579461675871223700059176558937574752862678161658805104108466684435764851520254471856501288923879831190914123011277120964359275635343725654605803725905444881805274733667500417367126064059774978709288321637811290511540465900835775177451896288975858787784202133354920333897809808539382983127953380757654932580323610584754738105430246318990911829511458919116058177592790155442253586866981912075242988016378104228053918413048762073530282860768079662185253552074312170949407270821838224588578920746177265447266318444873554614880169790750942535054419315470974351305695013777020401151255394429770320918646548527239167378913396396022512251518413216018421349275266373923973578702707334588517114160885393957307418048143397921802712796905982470342677142683863182929684365530981053838951502223237987689507650398013601033793400865478380181084174102091209352700409446720687592235631160338478643082878437433408736154817471352371659148493060692296680000255607777295590608869654092545930028843644410040644793331095409409805962491730016032236817254644233280510116508566061493800 j.val
  caps := ![cap_adv350B3Span14_10_0,cap_adv350B3Span14_10_1,cap_adv350B3Span14_10_2,cap_adv350B3Span14_10_3,cap_adv350B3Span14_10_4,cap_adv350B3Span14_10_5,cap_adv350B3Span14_10_6,cap_adv350B3Span14_10_7,cap_adv350B3Span14_10_8,cap_adv350B3Span14_10_9,cap_adv350B3Span14_10_10]
  extra := asRow 0 0

private def leaf_adv350B3Span14_10_0 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4322122746382155316227336845475662831726134671405945168331001362151498348690276777153636255059156379453233078421980986179918370810864964601384390865434554156613848822927540752311379273921960029313883412002032680409041303449467734286203510590046464 (-2489039544607572111/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_1 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4312030706537991776479419310471530688675934602884720378569297646687405615354394799713413917453855721992424084160289284346586672687474906450629835444569912705803950469657663740761485734762629852993575135812059246285695870335202143959899625138892928 (-1241613844771791189/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_2 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4168867004082836176471672011473275129254827201423751283523903440669044459624369381468441747856184499108070701192790977184221860579269730254194803184564702746269906346884270815791899095672611329864217151380977944731067471830838007174828958574739713 (-2400782066185004589/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_3 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4282793234441147427548811366925075232399771087850242861753872693887408240688823698815351296578824928349007588537263772434113822824057838475266298675015147441838967603747136188013663004828344243986695659585649863267091220437586233863845117703565442 (-493278066564157530657/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_4 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4044755069115123482632110964304422082581544869449255639273397822344458246392710778203007277903456807439382458964544151309667471916366068619582124900210584474821729895028397577002505505911951018543645366693885578111177347079693648466960191442706562 (-2329308057383567661/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_5 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4145969902069061482614009849905356130767243204143242742370703509414177983734644692702436794784448107391240962466866531026074988314953362254240809204729034317740296211937974408446422015086189286078777523900077749907889063311611903037352802905149570 (-2387596051128487239/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_6 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4319100677215903586017506552287758205878496628327421227827049735291363423570568494924062830470067190193135562182611092386276018851189440558374284809223825033542156972255226498908831798407729010901713229375148081320114704470627557216958798632730754 (-621824793825208509/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_7 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4256992524705030825908462756485318800446228308336198727306713404509468272666775566961874201643566620966075933795476748654809963211022904866271366467844464665524115298446607373811159064593051815404535358281416309798177967271556621561882199951180034 (-49030642648343553/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_8 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4100219639214748986397648887002376575568958080409368523395355355075303605192896323378774669109174626763343904720431697231474766064805380080512454831755425382326334677802930543964124373023733207374694794499825685914066700112853861911634338185461890 (-1235681886848496741/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_9 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4222368651386851116208085448599013155877226548505367594417465092854831036531971985054039157358582471874962278102436061241433689804840820791032212485355844225137158328803530553224928307272972424239471137183921548788046451109650522908822463234380040 (-2431592813804343621/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_10_10 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4312315555779546638409687082341689871080085133188267810049653065609164004894139509376623896949850465826947024788385373877137313415843273625820880847112071775500085442196402755884263409186592901596791377361887237842631911649840643315555217770287234 (-2483391782009486679/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_10 : ChartTree 60 11 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.leaf leaf_adv350B3Span14_10_0)
                    (.leaf leaf_adv350B3Span14_10_1))
                  (.leaf leaf_adv350B3Span14_10_2))
                (.leaf leaf_adv350B3Span14_10_3))
              (.leaf leaf_adv350B3Span14_10_4))
            (.leaf leaf_adv350B3Span14_10_5))
          (.leaf leaf_adv350B3Span14_10_6))
        (.split 0 false
          (.leaf leaf_adv350B3Span14_10_7)
          (.leaf leaf_adv350B3Span14_10_8)))
      (.leaf leaf_adv350B3Span14_10_9))
    (.leaf leaf_adv350B3Span14_10_10)

private theorem support_adv350B3Span14_10 : ∀ j, ((model_adv350B3Span14_10.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_10_0_valid : leaf_adv350B3Span14_10_0.Valid model_adv350B3Span14_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B3Span14_10_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_1_valid : leaf_adv350B3Span14_10_1.Valid model_adv350B3Span14_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_10_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_2_valid : leaf_adv350B3Span14_10_2.Valid model_adv350B3Span14_10 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_10_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_3_valid : leaf_adv350B3Span14_10_3.Valid model_adv350B3Span14_10 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B3Span14_10_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_4_valid : leaf_adv350B3Span14_10_4.Valid model_adv350B3Span14_10 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv350B3Span14_10_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_5_valid : leaf_adv350B3Span14_10_5.Valid model_adv350B3Span14_10 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B3Span14_10_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_6_valid : leaf_adv350B3Span14_10_6.Valid model_adv350B3Span14_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B3Span14_10_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_7_valid : leaf_adv350B3Span14_10_7.Valid model_adv350B3Span14_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B3Span14_10_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_8_valid : leaf_adv350B3Span14_10_8.Valid model_adv350B3Span14_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B3Span14_10_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_9_valid : leaf_adv350B3Span14_10_9.Valid model_adv350B3Span14_10 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_10_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_10_10_valid : leaf_adv350B3Span14_10_10.Valid model_adv350B3Span14_10 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_10) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B3Span14_10_10 (by decide +kernel)

private theorem valid_adv350B3Span14_10 : tree_adv350B3Span14_10.Valid model_adv350B3Span14_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_10_0_valid,leaf_adv350B3Span14_10_1_valid⟩,leaf_adv350B3Span14_10_2_valid⟩,leaf_adv350B3Span14_10_3_valid⟩,leaf_adv350B3Span14_10_4_valid⟩,leaf_adv350B3Span14_10_5_valid⟩,leaf_adv350B3Span14_10_6_valid⟩,⟨leaf_adv350B3Span14_10_7_valid,leaf_adv350B3Span14_10_8_valid⟩⟩,leaf_adv350B3Span14_10_9_valid⟩,leaf_adv350B3Span14_10_10_valid⟩

theorem middlePrimal_replay_adv350B3Span14_10 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_10.orders model_adv350B3Span14_10.signs := by
    simpa only [model_adv350B3Span14_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_10.orders model_adv350B3Span14_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_10.orders model_adv350B3Span14_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_10.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_10_0_valid
    · exact cap_adv350B3Span14_10_1_valid
    · exact cap_adv350B3Span14_10_2_valid
    · exact cap_adv350B3Span14_10_3_valid
    · exact cap_adv350B3Span14_10_4_valid
    · exact cap_adv350B3Span14_10_5_valid
    · exact cap_adv350B3Span14_10_6_valid
    · exact cap_adv350B3Span14_10_7_valid
    · exact cap_adv350B3Span14_10_8_valid
    · exact cap_adv350B3Span14_10_9_valid
    · exact cap_adv350B3Span14_10_10_valid
  have hExtra : model_adv350B3Span14_10.extra.eval (chartPoint p X)≤model_adv350B3Span14_10.extra.bound := by
    simp only [model_adv350B3Span14_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_10.signs i (model_adv350B3Span14_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_10 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_10 valid_adv350B3Span14_10
private def cap_adv350B3Span14_11_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_11_2_valid : cap_adv350B3Span14_11_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_11_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_11 : ChartReplay 64 58 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 18162020799866169629859653187523332228636031951796360518320811932795683462197315841536083710408781154740439464456810110165133939449157186836142527244696679329563996714389949817607226567645138385980049693712406036106059738226110607814877269982597235388290482327936243502079179196902237496700934841736073207851756270986721833609610211533508293183674090530984407432355019138303480958045659160579962683162755082835976802288959469560832546951484762338419370690727256943584734563067296358756449947349026499994515041453162922447706288882601730711911897977927410232490655259095455888536928576986215278399152938285181863368383378758671980041136736819098409753778076151800466269944262434725078229242567315067617133701341902173437900386459111355317023067646507745901142522118608064836551547243710228340493156057888993123096435310658771196907074419602147429514578875870322873590327653771364086253086527590987452597599460814985858164523416342514628579420277041000391368487320666987779483543376651776050217917757077309637029277519971176249113801571940597760188504885319395115511812861631961695697493711209110714938315290820809532424308797311496487633383213578621634989075301358547923233125163805052554882185638652326405873465067343972213508684632924169878839828275004314138793260770424386558569707315677297039972783739904191312153804226044888523714847254998559505322147570462527612160772951803840959257601919855054143528798315348595588162280297553931944392563613513027837916989995260325656168367537043723609755578655 j.val
  caps := ![cap_adv350B3Span14_10_0,cap_adv350B3Span14_10_1,cap_adv350B3Span14_11_2,cap_adv350B3Span14_10_3,cap_adv350B3Span14_10_4,cap_adv350B3Span14_10_2,cap_adv350B3Span14_10_6,cap_adv350B3Span14_10_7,cap_adv350B3Span14_10_8,cap_adv350B3Span14_10_9,cap_adv350B3Span14_10_10]
  extra := asRow 0 0

private def leaf_adv350B3Span14_11_0 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4322192213548141448010047690425464392097152168277158639614007266956747539472247382615854644659978521010853340870741474323059853091173835943280532251302403106080328375894129370788944870707982902252921948520783448586154643211930787142984046582726912 (-2489079546350098011/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_1 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4311842751881165308088210869044826599703252276636399096599245852411385393469759445204010261036854209169052038321661829925188495289026902883940603898889379213942588202609734999838540993110588216924688241272168152318183120693329635339567569295065216 (-496623901502936158239/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_2 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4188458568176166962229454412180775685870035925333934143163178811263564364432903499982758148127482112352822877594073291485946604845026229403870679115093563693613086646997146705925942037948085609890829909146732917315731514265213555557623474632032513 (-2412064578483158379/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_3 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4277365132082675330853371720069046722611484627296079775512408747037982408856300144842313394330711779802205065149307958783852809251229019222320996800301834698623622603288946294614930519179730259248954914859339334228350361350884722353794091117568130 (-492652879107799560513/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_4 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3903271263499219158305627698387456122618317301126520199367656016644305137435683316560844537162247855783661829123753140105017164376826848232907873846844706489781863132240367067914738335473977711574640480136106487895848308973701452802062579590004997 (-2247829866411737439/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_5 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4246492668056274752581978011909290477627275991395060338158344280414730014923705412258523430816120298780445340123270824446976994524527742475964122394964960963892616698363862494027353795748676710676863048573240656345266924429835032224947675721138437 (-1222742702513051613/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_6 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4301193932831855832832685452352259830074033538824033633368536665860951070961259414644669247216181043206034168730964179523223467209656162978675495310320317828537478292612240128316846416369469271361056094125692786628688335466791533160113292021465218 (-619246744666270881/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_7 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4003211880570124645174568035674882054508884025444467524709763394075721754719698353772077734092164158656304780149933691254541618293231182311744699855584191843323879119628056808005355255268986661646951852885136860878786821366517659476195289061687559 (-1230617965581902391/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_8 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4216595505328408901219470967153099549943552134058580387521400825126515740302495376200073599932303194324498308032263088125281297180444361089140908155844962280425665997126307360207695648787737615827034127745517630515429739075141409360656344035238152 (-242826815633093708301/50000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_11_9 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4304625277430856795163574994922720645747499671037432027562742571412814093771591784761250828486271205320121762169506947643652032912154249949783136747003800923459818460737210384419896078780282511346638305838625643248262842998109981754593245390983298 (-49579260741630417/10000000000000000:ℚ) true)

private def tree_adv350B3Span14_11 : ChartTree 58 11 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.split 1 true
                (.split 0 false
                  (.leaf leaf_adv350B3Span14_11_0)
                  (.leaf leaf_adv350B3Span14_11_1))
                (.leaf leaf_adv350B3Span14_11_2))
              (.leaf leaf_adv350B3Span14_11_3))
            (.leaf leaf_adv350B3Span14_11_4))
          (.leaf leaf_adv350B3Span14_11_5))
        (.split 1 false
          (.leaf leaf_adv350B3Span14_11_6)
          (.leaf leaf_adv350B3Span14_11_7)))
      (.leaf leaf_adv350B3Span14_11_8))
    (.leaf leaf_adv350B3Span14_11_9)

private theorem support_adv350B3Span14_11 : ∀ j, ((model_adv350B3Span14_11.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_11_0_valid : leaf_adv350B3Span14_11_0.Valid model_adv350B3Span14_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B3Span14_11_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_1_valid : leaf_adv350B3Span14_11_1.Valid model_adv350B3Span14_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_11_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_2_valid : leaf_adv350B3Span14_11_2.Valid model_adv350B3Span14_11 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_11_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_3_valid : leaf_adv350B3Span14_11_3.Valid model_adv350B3Span14_11 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B3Span14_11_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_4_valid : leaf_adv350B3Span14_11_4.Valid model_adv350B3Span14_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_11_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_5_valid : leaf_adv350B3Span14_11_5.Valid model_adv350B3Span14_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B3Span14_11_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_6_valid : leaf_adv350B3Span14_11_6.Valid model_adv350B3Span14_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B3Span14_11_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_7_valid : leaf_adv350B3Span14_11_7.Valid model_adv350B3Span14_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B3Span14_11_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_8_valid : leaf_adv350B3Span14_11_8.Valid model_adv350B3Span14_11 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_11_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_11_9_valid : leaf_adv350B3Span14_11_9.Valid model_adv350B3Span14_11 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_11) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B3Span14_11_9 (by decide +kernel)

private theorem valid_adv350B3Span14_11 : tree_adv350B3Span14_11.Valid model_adv350B3Span14_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_11_0_valid,leaf_adv350B3Span14_11_1_valid⟩,leaf_adv350B3Span14_11_2_valid⟩,leaf_adv350B3Span14_11_3_valid⟩,leaf_adv350B3Span14_11_4_valid⟩,leaf_adv350B3Span14_11_5_valid⟩,⟨leaf_adv350B3Span14_11_6_valid,leaf_adv350B3Span14_11_7_valid⟩⟩,leaf_adv350B3Span14_11_8_valid⟩,leaf_adv350B3Span14_11_9_valid⟩

theorem middlePrimal_replay_adv350B3Span14_11 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_11.orders model_adv350B3Span14_11.signs := by
    simpa only [model_adv350B3Span14_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_11.orders model_adv350B3Span14_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_11.orders model_adv350B3Span14_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_11.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_10_0_valid
    · exact cap_adv350B3Span14_10_1_valid
    · exact cap_adv350B3Span14_11_2_valid
    · exact cap_adv350B3Span14_10_3_valid
    · exact cap_adv350B3Span14_10_4_valid
    · exact cap_adv350B3Span14_10_2_valid
    · exact cap_adv350B3Span14_10_6_valid
    · exact cap_adv350B3Span14_10_7_valid
    · exact cap_adv350B3Span14_10_8_valid
    · exact cap_adv350B3Span14_10_9_valid
    · exact cap_adv350B3Span14_10_10_valid
  have hExtra : model_adv350B3Span14_11.extra.eval (chartPoint p X)≤model_adv350B3Span14_11.extra.bound := by
    simp only [model_adv350B3Span14_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_11.signs i (model_adv350B3Span14_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_11 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_11 valid_adv350B3Span14_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_10 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_11 p ha hb X h

#print axioms solution
