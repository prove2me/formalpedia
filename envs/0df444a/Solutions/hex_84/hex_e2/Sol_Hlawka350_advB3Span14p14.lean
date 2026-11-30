-- Prove2me | solution 1 for Hlawka350.advB3Span14p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:17:55.869936+00:00
-- url     : https://prove2.me/submissions/d772f9c6-c82d-4e73-975c-23a76282c504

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
private def cap_adv350B3Span14_26_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_0_valid : cap_adv350B3Span14_26_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_1_valid : cap_adv350B3Span14_26_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_2_valid : cap_adv350B3Span14_26_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_2) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_3_valid : cap_adv350B3Span14_26_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_4_valid : cap_adv350B3Span14_26_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_4) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_5_valid : cap_adv350B3Span14_26_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_6_valid : cap_adv350B3Span14_26_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_7_valid : cap_adv350B3Span14_26_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_8_valid : cap_adv350B3Span14_26_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_8) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_26_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_26_9_valid : cap_adv350B3Span14_26_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_26_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_26 : ChartReplay 64 41 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 150784103417085895769152322588428599551490673648079534909280017050935440837378482138907532856551676221478238892376059009665626462516405614631597083717405211968417124161331536795277029940629814044213427286512030417862060264106195567076325107650657735872854468787907502607773191064322924540594233815301210309201327466050920524060372152348535098059610891323357762800043345792095072255547238417052247957291379407884223685705603796513605291250832109349181509217483719435485066667250415827492808165563133977186149203902551949768080421216350445779253442037095544272994888883564437535960448623347844218351811105119819677554130456524477377659148354483035066888495872717340121688895684107374597362326207097071798831107307979025548408835444757241471707518456984235123164022343486915952865494566136839277589312720629642477070660173914748815089670198191339481867809128392725458233824462505920029299116919962990724484306961457680105319907280097754128305186177708003216636732655466910571350121266128849498348907701810120876426552530834010884592401445600249376829537126649983570 j.val
  caps := ![cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_1,cap_adv350B3Span14_26_2,cap_adv350B3Span14_26_3,cap_adv350B3Span14_26_4,cap_adv350B3Span14_26_5,cap_adv350B3Span14_26_6,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_8,cap_adv350B3Span14_26_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_26_0 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4322086801616852734260651065038715636350019545822938344973798833640444502356698985569412928283502551987626006659819041820057242849878309102696479230685617373477820723084944103083898490637422190413750283593723857022013460185878698748904387695730816 (-1244509441565093889/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_1 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4279673489282226534535685606491591352747180529804786886308841818420434726027178985192679306256529319571317573808234000194062167864665156714568271726077254738487444703039161784562317297609704377677632787100137169467112159450632232331620940059558018 (-1232296879414476561/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_2 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 3980928522400420894941087609494264032057795177605915534497080192779474295871585634150118806510149988248086819328877641402667898103063165788814981630334366184755234152035370889373260533645525775591695212916333399524281425384212711633640663234662530 (-2292551437942527789/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_3 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4079935721638448063970047616038195717074337971290296920538110263049305409206535330730556750403179074516494259219051029186326361714438933835564448876119415337201521284748341158313171781110397523444210585951620414554351021659881487416530275757613184 (-2349568038786458739/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_4 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4069056882138136086052161460933218493211975256205324178056839883485835701731407387575001856059436883070833259558545389206049232057635917862903684290335519190137081435295555496808744730731888117510320270244964351063689347836272738842460772792668294 (-1171651542459951393/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_5 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4260285794520794468360191327620865877781773369716518843535575739982110064371661469964975914002027067765485504011917549398175716445410718554329560304334943633022148797697308681398115519577373427156633550629701671172297343658411483776825951431581824 (-306678581961834399/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_6 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4310154702352391703948473810197691485671705014003139057958925838363404364058383181500247660237831272827067283410430918883091724924025855409142395300363158321465450454892421605808211231847983508859505488607451418328090144121233787047619060084854914 (-2482147347363077553/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_26_7 : ReplayLeaf 41 10 := (decodeReplayLeaf 16 4156814281479159654360436146319732312731460854950505088657228231947549142546336255978846638035466625008571567066324334391751866924872924678943465678650370776813875856684718859000963524491288669410091871573977081111833208933347575217370061123399810 (-74807534461066689/15625000000000000:ℚ) true)

private def tree_adv350B3Span14_26 : ChartTree 41 10 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv350B3Span14_26_0)
                (.leaf leaf_adv350B3Span14_26_1))
              (.leaf leaf_adv350B3Span14_26_2))
            (.leaf leaf_adv350B3Span14_26_3))
          (.leaf leaf_adv350B3Span14_26_4))
        (.leaf leaf_adv350B3Span14_26_5))
      (.leaf leaf_adv350B3Span14_26_6))
    (.leaf leaf_adv350B3Span14_26_7)

private theorem support_adv350B3Span14_26 : ∀ j, ((model_adv350B3Span14_26.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_26_0_valid : leaf_adv350B3Span14_26_0.Valid model_adv350B3Span14_26 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv350B3Span14_26_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_1_valid : leaf_adv350B3Span14_26_1.Valid model_adv350B3Span14_26 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_26_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_2_valid : leaf_adv350B3Span14_26_2.Valid model_adv350B3Span14_26 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B3Span14_26_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_3_valid : leaf_adv350B3Span14_26_3.Valid model_adv350B3Span14_26 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_26_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_4_valid : leaf_adv350B3Span14_26_4.Valid model_adv350B3Span14_26 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_26_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_5_valid : leaf_adv350B3Span14_26_5.Valid model_adv350B3Span14_26 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_26_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_6_valid : leaf_adv350B3Span14_26_6.Valid model_adv350B3Span14_26 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_26_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_26_7_valid : leaf_adv350B3Span14_26_7.Valid model_adv350B3Span14_26 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_26) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_26_7 (by decide +kernel)

private theorem valid_adv350B3Span14_26 : tree_adv350B3Span14_26.Valid model_adv350B3Span14_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_26_0_valid,leaf_adv350B3Span14_26_1_valid⟩,leaf_adv350B3Span14_26_2_valid⟩,leaf_adv350B3Span14_26_3_valid⟩,leaf_adv350B3Span14_26_4_valid⟩,leaf_adv350B3Span14_26_5_valid⟩,leaf_adv350B3Span14_26_6_valid⟩,leaf_adv350B3Span14_26_7_valid⟩

theorem middlePrimal_replay_adv350B3Span14_26 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_26.orders model_adv350B3Span14_26.signs := by
    simpa only [model_adv350B3Span14_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_26.orders model_adv350B3Span14_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_26.orders model_adv350B3Span14_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_26.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_1_valid
    · exact cap_adv350B3Span14_26_2_valid
    · exact cap_adv350B3Span14_26_3_valid
    · exact cap_adv350B3Span14_26_4_valid
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_26_6_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_8_valid
    · exact cap_adv350B3Span14_26_9_valid
  have hExtra : model_adv350B3Span14_26.extra.eval (chartPoint p X)≤model_adv350B3Span14_26.extra.bound := by
    simp only [model_adv350B3Span14_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_26.signs i (model_adv350B3Span14_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_26 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_26 valid_adv350B3Span14_26
private def model_adv350B3Span14_27 : ChartReplay 64 25 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 28221939687524809872079975519895237753082425292740482051611505556759348651654698674592294708926478296450789679838560438389694104260070380282933947077440154975730070703537689533339278298943269006701623819336717174360720379939989823353614788060028362132317707610636029310183800034383985681198386720296174032904159167361012108533149911396430548779456447865920216381863906726607008078964136064517306174493376658694508222151801926847651433123475540632923414956175624899645767087281360653629216794307136364805079975507120442062282515532325304331708004273426130741850416427890151095938878784945963957273243476040059758477866413924550254377721483458338533 j.val
  caps := ![cap_adv350B3Span14_26_5,cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_6,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_8,cap_adv350B3Span14_26_4,cap_adv350B3Span14_26_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_27_0 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 4320706392394589890591226125343015852249586356432087666977350760599230333172234757199679487647333504593264823826165050703948336304287239112222955831859979180273201296352943569922102974084399559631920125848504251850782348300355366934126901624656128 (-2488223876137034679/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_27_1 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 4176091380969958630093591558983843210572139939058019955700579806738408482686716374601476475144397410385125563622972125048682710096593033126278673080254070512143346472746818963627538346790673939058974494260527487434410259008215413255527498310369408 (-2404942488276899913/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_27_2 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 4197200569520053927261565704136876605814595682917649470615149433028483478327161022911311601064803932007039366803707311203922826911046852339791076621043223593889676895287819532827528261354383203580436618889548819532061113782361251480839883603841154 (-302137363066094874513/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_27_3 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 4173896406062698208724668277172218629505801707951072888177873539561082543192064096076557076990130530572507982144904919732438025165989463727275056663980360183732123715960208170072767681884410049651218062940004359529130774410705304914870637186953344 (-2471649426357817660821/500000000000000000000:ℚ) true)

private def tree_adv350B3Span14_27 : ChartTree 25 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B3Span14_27_0)
        (.leaf leaf_adv350B3Span14_27_1))
      (.leaf leaf_adv350B3Span14_27_2))
    (.leaf leaf_adv350B3Span14_27_3)

private theorem support_adv350B3Span14_27 : ∀ j, ((model_adv350B3Span14_27.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_27_0_valid : leaf_adv350B3Span14_27_0.Valid model_adv350B3Span14_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_27_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_27_1_valid : leaf_adv350B3Span14_27_1.Valid model_adv350B3Span14_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_27_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_27_2_valid : leaf_adv350B3Span14_27_2.Valid model_adv350B3Span14_27 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_27) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_27_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_27_3_valid : leaf_adv350B3Span14_27_3.Valid model_adv350B3Span14_27 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_27) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_27_3 (by decide +kernel)

private theorem valid_adv350B3Span14_27 : tree_adv350B3Span14_27.Valid model_adv350B3Span14_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_27_0_valid,leaf_adv350B3Span14_27_1_valid⟩,leaf_adv350B3Span14_27_2_valid⟩,leaf_adv350B3Span14_27_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_27 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_27.orders model_adv350B3Span14_27.signs := by
    simpa only [model_adv350B3Span14_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_27.orders model_adv350B3Span14_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_27.orders model_adv350B3Span14_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_27.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_6_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_8_valid
    · exact cap_adv350B3Span14_26_4_valid
    · exact cap_adv350B3Span14_26_9_valid
  have hExtra : model_adv350B3Span14_27.extra.eval (chartPoint p X)≤model_adv350B3Span14_27.extra.bound := by
    simp only [model_adv350B3Span14_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_27.signs i (model_adv350B3Span14_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_27 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_27 valid_adv350B3Span14_27
private def model_adv350B3Span14_28 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 5091209170806446050153117240421278878009066027414746871572763474001215058847075785008942299918473810896338363611230684631710319329420791566940317224434954892526779723118389133892739946821405815386608637228778533042088565264730642285304867434901530547503470925646508377996396374600173528391209012599529768341765661927343143233416961479099989770155254870627651674233136239572367748895708121011088761042872877890637408363513385531400016304070829222745414501258492225820 j.val
  caps := ![cap_adv350B3Span14_26_5,cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_28_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4301998444401342050328158655977827757421221487499611400996466414885501356481312633307600724693285874800934124244727293795541600197949642695149317462378083708062059905810016567388457671851727018934531499830159375806708877364968004531969777702830336 (-247745031669038709/50000000000000000:ℚ) true)
private def leaf_adv350B3Span14_28_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4132001167193188453691098683586516087909469530773596796885749115762020870381710530157193534752299608627066250907082058263387593902311685086374726393474259772800887499385972602652650169008789829744198900966559039689140712230090084780274681896112256 (-475910336237440059/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_28_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3984894089561993900637549308943124872169350581452617582365586498672583244718347365048636167178190116855577455757882705360472437302631523926839062286845642413986543714700762328855482318689502997628433710525910638056927801341896711573506865196884224 (-229483510152077117751/50000000000000000000:ℚ) true)

private def tree_adv350B3Span14_28 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_28_0)
      (.leaf leaf_adv350B3Span14_28_1))
    (.leaf leaf_adv350B3Span14_28_2)

private theorem support_adv350B3Span14_28 : ∀ j, ((model_adv350B3Span14_28.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_28_0_valid : leaf_adv350B3Span14_28_0.Valid model_adv350B3Span14_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_28_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_28_1_valid : leaf_adv350B3Span14_28_1.Valid model_adv350B3Span14_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_28_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_28_2_valid : leaf_adv350B3Span14_28_2.Valid model_adv350B3Span14_28 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_28) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_28_2 (by decide +kernel)

private theorem valid_adv350B3Span14_28 : tree_adv350B3Span14_28.Valid model_adv350B3Span14_28 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_28_0_valid,leaf_adv350B3Span14_28_1_valid⟩,leaf_adv350B3Span14_28_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_28 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_28.orders model_adv350B3Span14_28.signs := by
    simpa only [model_adv350B3Span14_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_28.orders model_adv350B3Span14_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_28.orders model_adv350B3Span14_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_28.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_9_valid
  have hExtra : model_adv350B3Span14_28.extra.eval (chartPoint p X)≤model_adv350B3Span14_28.extra.bound := by
    simp only [model_adv350B3Span14_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_28.signs i (model_adv350B3Span14_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_28 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_28 valid_adv350B3Span14_28
private def model_adv350B3Span14_29 : ChartReplay 64 27 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 219616510001801733694026825442021093022772368625639263858704991386451206046188228852397417896348023814188986823872585373206520168267736131405773689922893965900875232954859564207908542647157574511907045141593986521337135841030423402416559669086156687524094408173892968670675527728209722638207985971562775810255704777637302347923877038624328056189154233141843663852458350477184283169169071255994861082885619216801198000007437378580119326920844901629663523501339194677922058486601169048760101789269877305536538907903046513992915075465496973825330723031113748965431424642757508478099844319384665783656034873758861689177893412227060303399653574205768569483536653826908187081265597555843158473006480479716 j.val
  caps := ![cap_adv350B3Span14_26_5,cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_8,cap_adv350B3Span14_26_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_29_0 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4321695446472891809369033142595908322616451728510150316798560385050158710918059792365035159299937386448745602534627411105762765283552270183406938631541364532839606907244405624883656288775645713602034810195314029819473603550343517321159290118021376 (-1244396745492167121189/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_29_1 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4160082676475457658420729832218817365662401300734206455403877359394129488191836090852803181595298826447264271204421654917543484438898582167358429869067802315275538715563772179826186971037608954886163888402461867944673145962582883179688631568396544 (-1197861673628216443311/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_29_2 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4181846736974269354098751009568926237060598187168041750551241984112754716084341137752419375702647948180746323031146205095077895198789676972820587583815218104978156749438572739546844907837029333190109486910842209321126329161942680485473109776547974 (-481651375772849631/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_29_3 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4079266575971336353828134479049190462818325677287862891508155135826541859415098727131885246206895035466382911454225754054203804397347381546178906009251546228046393425092567662728756607732644430679559219148597357750550635234127426358112419374358656 (-187934611675023/40000000000000:ℚ) true)
private def leaf_adv350B3Span14_29_4 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4276551217570961802548981509490596468272865812641742293014770060355309463877349085575019828324227330755148668722914904026030898428707494715092542094617918133040158694801729378958719865656201710851029229961495422294946726203770091394910337196691586 (-49255913779832673/10000000000000000:ℚ) true)

private def tree_adv350B3Span14_29 : ChartTree 27 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B3Span14_29_0)
          (.leaf leaf_adv350B3Span14_29_1))
        (.leaf leaf_adv350B3Span14_29_2))
      (.leaf leaf_adv350B3Span14_29_3))
    (.leaf leaf_adv350B3Span14_29_4)

private theorem support_adv350B3Span14_29 : ∀ j, ((model_adv350B3Span14_29.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_29_0_valid : leaf_adv350B3Span14_29_0.Valid model_adv350B3Span14_29 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_29_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_29_1_valid : leaf_adv350B3Span14_29_1.Valid model_adv350B3Span14_29 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_29_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_29_2_valid : leaf_adv350B3Span14_29_2.Valid model_adv350B3Span14_29 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_29) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_29_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_29_3_valid : leaf_adv350B3Span14_29_3.Valid model_adv350B3Span14_29 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_29) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_29_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_29_4_valid : leaf_adv350B3Span14_29_4.Valid model_adv350B3Span14_29 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_29) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_29_4 (by decide +kernel)

private theorem valid_adv350B3Span14_29 : tree_adv350B3Span14_29.Valid model_adv350B3Span14_29 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_29_0_valid,leaf_adv350B3Span14_29_1_valid⟩,leaf_adv350B3Span14_29_2_valid⟩,leaf_adv350B3Span14_29_3_valid⟩,leaf_adv350B3Span14_29_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_29 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_29.orders model_adv350B3Span14_29.signs := by
    simpa only [model_adv350B3Span14_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_29.orders model_adv350B3Span14_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_29.orders model_adv350B3Span14_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_29.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_8_valid
    · exact cap_adv350B3Span14_26_9_valid
  have hExtra : model_adv350B3Span14_29.extra.eval (chartPoint p X)≤model_adv350B3Span14_29.extra.bound := by
    simp only [model_adv350B3Span14_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_29.signs i (model_adv350B3Span14_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_29 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_29 valid_adv350B3Span14_29
private def model_adv350B3Span14_30 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 340736243352222061320803416009079611051945952606721841727825642971467054646644146832182324454840856405379005684927844358377841195650764069149054697082513469692170068564899672361781995435175621223914591231801323452934950106000095903350315609479963309037717450900354814746268040000114854753036597819536840268966343796702095395189816678593938299192937951853217971594652226047606472807037546832483510250004722768821411463869766900209602440514469558153211884530271019100436631674969384317229964111679866209251232630495502108483807617381929237404080145804791061060221741717888589702326845612358038411417898251777068113865563877 j.val
  caps := ![cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_5,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_8,cap_adv350B3Span14_26_9]
  extra := asRow 0 0

private def leaf_adv350B3Span14_30_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4307262815749168455293684347358188656766242766106600512817822887430359962534838192943551209096463847946753313865764280768030731708977785334893083354984222619842469351667230585553150670061599059527980069407564832368798735111550888544160712135250054 (-310060242047275617/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_30_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4134046788995925412965753111612442111230377924818421629882766805154288400717477566636845016557171820040789356177892536246065782191767123815939852402536916148475213195576326572349869388035628859120998007350335820618798610537251872031433313439576192 (-4761459405179253/1000000000000000:ℚ) true)
private def leaf_adv350B3Span14_30_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4162965264324178292466470818787741131131762053242013183247853342523635320410938244007896047201574118262134030925566052886922121344999268432225889891279365530894353288608034651490976214973385153782540819822045431835358439784400811542842104915996806 (-1198691701626366963/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_30_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3976748484805877605081962467077103198262777759307725029718347571288623023970068311486189662903977696620790116846622380329965260061432238578973691037935605379569087483588357500721429738291110770297966243078014802458829187930218256136088389863723136 (-45802883757124821/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_30_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4043661853358238719039488010224805102907681248116070839835607206790955315228049394106278702976309502389817075685033431371798367845103647358549114622822673287976883434866447388111005158630568510327662139086407759967894425235040019234176142055137408 (-2328678482397124047/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_30 : ChartTree 24 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B3Span14_30_0)
          (.leaf leaf_adv350B3Span14_30_1))
        (.leaf leaf_adv350B3Span14_30_2))
      (.leaf leaf_adv350B3Span14_30_3))
    (.leaf leaf_adv350B3Span14_30_4)

private theorem support_adv350B3Span14_30 : ∀ j, ((model_adv350B3Span14_30.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_30_0_valid : leaf_adv350B3Span14_30_0.Valid model_adv350B3Span14_30 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_30_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_30_1_valid : leaf_adv350B3Span14_30_1.Valid model_adv350B3Span14_30 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_30_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_30_2_valid : leaf_adv350B3Span14_30_2.Valid model_adv350B3Span14_30 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_30) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_30_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_30_3_valid : leaf_adv350B3Span14_30_3.Valid model_adv350B3Span14_30 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_30) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_30_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_30_4_valid : leaf_adv350B3Span14_30_4.Valid model_adv350B3Span14_30 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_30) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_30_4 (by decide +kernel)

private theorem valid_adv350B3Span14_30 : tree_adv350B3Span14_30.Valid model_adv350B3Span14_30 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_30_0_valid,leaf_adv350B3Span14_30_1_valid⟩,leaf_adv350B3Span14_30_2_valid⟩,leaf_adv350B3Span14_30_3_valid⟩,leaf_adv350B3Span14_30_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_30 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_30.orders model_adv350B3Span14_30.signs := by
    simpa only [model_adv350B3Span14_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_30.orders model_adv350B3Span14_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_30.orders model_adv350B3Span14_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_30.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_8_valid
    · exact cap_adv350B3Span14_26_9_valid
  have hExtra : model_adv350B3Span14_30.extra.eval (chartPoint p X)≤model_adv350B3Span14_30.extra.bound := by
    simp only [model_adv350B3Span14_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_30.signs i (model_adv350B3Span14_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_30 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_30 valid_adv350B3Span14_30
private def cap_adv350B3Span14_31_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_31_8_valid : cap_adv350B3Span14_31_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_31_8) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_31 : ChartReplay 64 64 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 2172658805646664233655535896164472321911613586262742183157848645000328226789006392593997173456534579599578148670905387894195653443945317574237352087200208203472308841950279749107090655927726998661429155238434022507573581432198660457404656638445339446474752184889746281701760314655395660868603675127033294612607717060358978080352288022719565566797866864396679610766186388862486870858163473494690335722959623835014297402762802364826868595149051496435839260699128564693100098976728977334278480794503090519767914543026350465611716735503973401673839773556585023550880890509573029138211550598065662443104538271463243372354873714928824089097449937856366876354999049953044683172243992097005617419145363668641063194251944967760541768291149078928560430547346991710285206553369666679512917087945507399947223451941784481932648935070038546437090252053792347479810342974382332545494484050155283133382391459036860975866380956175116984474698840729771293812824915442204699521734153066547988355097638212220779709434719874735332973181254835080985077151892736927398793752781709490746206801385353537695274949384999772371689981979075801851176235410613125315811350393811333180147764356824626997905106452898545984993429720983567061285307165902768119217968638088939003940175919237659384553727695953867397354140818979839869661955674369611306870412478632699598035321618707344814924670244137290856533584278515495143126408299699311026529879201817463160184626160596929204627626805145526544829227260764926870621577442177275798423803721973811364969686563309117664147024676270338610747493741137522116350177107433583809401966843792426868948041417011523114162728449059200912251193630273396455 j.val
  caps := ![cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_3,cap_adv350B3Span14_26_6,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_8,cap_adv350B3Span14_26_9,cap_adv350B3Span14_26_4,cap_adv350B3Span14_26_5,cap_adv350B3Span14_31_8]
  extra := asRow 0 0

private def leaf_adv350B3Span14_31_0 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4318470367523476540656660450090551225408328791371587643876203024332355392571880135037735669070251309482803002506957692482074470279748528075211491297758672841608348434727505830022021160020042763911958906408208869182669621209187659758310243095019776 (-38858377888504408671/7812500000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_1 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3940293277789411671782097131477631515285174193834980817408267408890064573499198682264559157905096602583853565794174552657110238463873537859678465781139658836464549613515490186725123334486952976374370105887340948764219673022043771920165705316270210 (-7091094425560227/1562500000000000:ℚ) true)
private def leaf_adv350B3Span14_31_2 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4146868703530136862187270973324067827475768757954845816091389716544302091610442804338235810563173706572381043498641987000899588954745328424678146961589111656823088129490556099479919961215323671950905626400711636147776439624392373432605032620523778 (-74628550807642486539/15625000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_3 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4177500155300493149511949110984483802030949795466687672773833037826278453086648067970999015714039905253367844272792301418230005826350297020803149551403250411927817854972395740147167749152659423690319849872976961075351548146122198057557428437287170 (-2405753777424143571/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_4 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4254042735773353691783351560140082909886754932535084412062771697635256086855331270285670528995320241243605297953913747349900706647129108876331714155696337473847139620306220299467786176095377015451765429081381809542471164859673771352407391825592578 (-612458359496536377/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_5 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4285961062235393473925586638638359176665238228434569763105971908417023422279446884999043508528312710958909159595060765064059709799537233583752921725213608376341743594609851889882382121353760426746066651640627496030390930402008846408729882413007110 (-2468214633011318229/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_6 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4308341132661304335191846575669193606389308373297221940893665520365299751465725883648527678766046324221538801328931232828459817306058670649066556056100691664854333586260888886351378265659213101898940036864081661051555534774535634154046967519936770 (-620275735859589729/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_7 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 4257256979199315615468277052603768851548662121670229880362720994750384536607480625164520865773595264158645181069876227350213498971217998470686697168907019651789482532940479919298794626106493647435220356507714407264992821984311690604751965450174720 (-2451684442364143165743/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_8 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3013836018477867740496568907865293976298744505431804610175845212792060972006519161045131578580619254390854342985577744712367845838001729135827040872572694254927094625914405875727047295633574982406893838762328534013625065737569718741774559034728578 (-481144322565544089609/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_9 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3874946059126973207556350332286769371665651326093405297946093026186692325747215938203203614860751343865084082152199226149193337862230553996001341614284714979412451193435885880331477548400424639354355318879940994113367680912863771476021132533465350 (-2472100054379113479/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_10 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3065327389665027928572858638848726786131644128453107600353002044702348459741282018283977651121252488604365953953883064149278213059081122254469057222255900610969252434773573051070318764794536471632644847115655291729865522804880942577084874053808256 (-601596064216103194479/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_31_11 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 2422058749798037488428890453112714767191252948934100631782213420866853233053842627253834132846133403449151737221283340162310328062659881974989392383670939109810320087727661355882938656981931266205319270404282857522354916475552636231190782149165320 (-605920665053637440463/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_31 : ChartTree 64 9 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B3Span14_31_0)
              (.leaf leaf_adv350B3Span14_31_1))
            (.leaf leaf_adv350B3Span14_31_2))
          (.leaf leaf_adv350B3Span14_31_3))
        (.leaf leaf_adv350B3Span14_31_4))
      (.leaf leaf_adv350B3Span14_31_5))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B3Span14_31_6)
        (.split 0 true
          (.leaf leaf_adv350B3Span14_31_7)
          (.leaf leaf_adv350B3Span14_31_8)))
      (.split 2 true
        (.leaf leaf_adv350B3Span14_31_9)
        (.split 0 true
          (.leaf leaf_adv350B3Span14_31_10)
          (.leaf leaf_adv350B3Span14_31_11))))

private theorem support_adv350B3Span14_31 : ∀ j, ((model_adv350B3Span14_31.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_31_0_valid : leaf_adv350B3Span14_31_0.Valid model_adv350B3Span14_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B3Span14_31_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_1_valid : leaf_adv350B3Span14_31_1.Valid model_adv350B3Span14_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_31_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_2_valid : leaf_adv350B3Span14_31_2.Valid model_adv350B3Span14_31 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_31_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_3_valid : leaf_adv350B3Span14_31_3.Valid model_adv350B3Span14_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_31_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_4_valid : leaf_adv350B3Span14_31_4.Valid model_adv350B3Span14_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_31_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_5_valid : leaf_adv350B3Span14_31_5.Valid model_adv350B3Span14_31 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv350B3Span14_31_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_6_valid : leaf_adv350B3Span14_31_6.Valid model_adv350B3Span14_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B3Span14_31_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_7_valid : leaf_adv350B3Span14_31_7.Valid model_adv350B3Span14_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B3Span14_31_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_8_valid : leaf_adv350B3Span14_31_8.Valid model_adv350B3Span14_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B3Span14_31_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_9_valid : leaf_adv350B3Span14_31_9.Valid model_adv350B3Span14_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B3Span14_31_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_10_valid : leaf_adv350B3Span14_31_10.Valid model_adv350B3Span14_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B3Span14_31_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_31_11_valid : leaf_adv350B3Span14_31_11.Valid model_adv350B3Span14_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B3Span14_31_11 (by decide +kernel)

private theorem valid_adv350B3Span14_31 : tree_adv350B3Span14_31.Valid model_adv350B3Span14_31 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_31_0_valid,leaf_adv350B3Span14_31_1_valid⟩,leaf_adv350B3Span14_31_2_valid⟩,leaf_adv350B3Span14_31_3_valid⟩,leaf_adv350B3Span14_31_4_valid⟩,leaf_adv350B3Span14_31_5_valid⟩,⟨⟨leaf_adv350B3Span14_31_6_valid,⟨leaf_adv350B3Span14_31_7_valid,leaf_adv350B3Span14_31_8_valid⟩⟩,⟨leaf_adv350B3Span14_31_9_valid,⟨leaf_adv350B3Span14_31_10_valid,leaf_adv350B3Span14_31_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_31 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_31.orders model_adv350B3Span14_31.signs := by
    simpa only [model_adv350B3Span14_31,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_31.orders model_adv350B3Span14_31.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_31.orders model_adv350B3Span14_31.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_31.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_3_valid
    · exact cap_adv350B3Span14_26_6_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_8_valid
    · exact cap_adv350B3Span14_26_9_valid
    · exact cap_adv350B3Span14_26_4_valid
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_31_8_valid
  have hExtra : model_adv350B3Span14_31.extra.eval (chartPoint p X)≤model_adv350B3Span14_31.extra.bound := by
    simp only [model_adv350B3Span14_31,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_31.signs i (model_adv350B3Span14_31.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_31 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_31,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_31 valid_adv350B3Span14_31
private def model_adv350B3Span14_32 : ChartReplay 64 34 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 3092210542649037629820600069668014081675050224643227502028672034799789655492266398522109728241555393743329196477167698058212072287753420378109298230857538403048374403597622064905551210684965687396193861807080703303196440227756536831298247082420421910863795927971168628778760683395856544263258343994822430204418612546621824582169270693373550028026343815161367784098420145346663803009238206854355258980089834271660817579886368504885208544031549735276662343848903234547248312524249844778217849021750143819007466098522951403573214627130645220185768925596776584885498146394828587805528438312652609677889071121694349033975426748619049425264790115343318982379306597000700462977115873710208156809248099278661983983741642258256318857316731086199128773095708201869097550422823457543575249123406689763310038840188133388409646546741631162705176169650181748024823080737817804799413621042536167 j.val
  caps := ![cap_adv350B3Span14_26_0,cap_adv350B3Span14_26_3,cap_adv350B3Span14_26_6,cap_adv350B3Span14_26_7,cap_adv350B3Span14_26_9,cap_adv350B3Span14_26_5,cap_adv350B3Span14_26_4,cap_adv350B3Span14_26_8]
  extra := asRow 0 0

private def leaf_adv350B3Span14_32_0 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 4324548861758468611943444079966264026949858474251308923470058684008530784265843059758007161063537891040594539225551847922838464958909242902805090829377122972910670125051818591479711847823164624238326752898574990931798155522357951521260707714343040 (-2490436691786287617/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_32_1 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3939044119054364378783156060321696587247935199626645602146265485227973269439983522147069043964540216380601888353274355317352600138589576673925905589692305851167562375979534691334289665171001812230190929687803370987093578116212640044701455643857026 (-2268430852053676011/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_32_2 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 4165958134880354728696692605269967658201086065257039283268970272898926096287229922932814736626204385377828309519420197624229279448474693964358888946737476018746801560747795921933538370760197266138230364611202634278202654266200919702669241774833922 (-299888364926065379031/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_32_3 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 4152777788523444054642791971757037899899241383127052583764572134881904219736745012745143347716485690810096220069528281879908707741125583516032399409888909120893690032460915252907366927663172379879093351675708359827228807704501761103915862154870914 (-23915165744772213/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_32_4 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 4223028628534117735723021881438401794104351152257034086664559565620705485636948668647504486922965108932527304920941760684950353964363890868358780060601657677671035696810328872979549249178155774948033357919795282277909607907545108163007454445601026 (-1242456139167244779/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_32_5 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 4292588156939077594409668687215597080301034632590843658916767086125586619492807508637772865979661163203163377467464379993074827779344876101093135965419628175433714761765562320123443949098355798581447902550169733034253968035271870160123586970943750 (-2472031043415179679/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_32_6 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 4265483303395773726694778399340940719818614419634998137092544141198416886805178445472173542205053201212263817265343377101792008822500380633306341902713045135009761387915187713679302288005089234759199462139453381291604064282046235479943618463838336 (-491284362887881191/100000000000000000:ℚ) true)

private def tree_adv350B3Span14_32 : ChartTree 34 8 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B3Span14_32_0)
              (.leaf leaf_adv350B3Span14_32_1))
            (.leaf leaf_adv350B3Span14_32_2))
          (.leaf leaf_adv350B3Span14_32_3))
        (.leaf leaf_adv350B3Span14_32_4))
      (.leaf leaf_adv350B3Span14_32_5))
    (.leaf leaf_adv350B3Span14_32_6)

private theorem support_adv350B3Span14_32 : ∀ j, ((model_adv350B3Span14_32.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_32_0_valid : leaf_adv350B3Span14_32_0.Valid model_adv350B3Span14_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B3Span14_32_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_32_1_valid : leaf_adv350B3Span14_32_1.Valid model_adv350B3Span14_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_32_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_32_2_valid : leaf_adv350B3Span14_32_2.Valid model_adv350B3Span14_32 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_32_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_32_3_valid : leaf_adv350B3Span14_32_3.Valid model_adv350B3Span14_32 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_32_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_32_4_valid : leaf_adv350B3Span14_32_4.Valid model_adv350B3Span14_32 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B3Span14_32_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_32_5_valid : leaf_adv350B3Span14_32_5.Valid model_adv350B3Span14_32 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv350B3Span14_32_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_32_6_valid : leaf_adv350B3Span14_32_6.Valid model_adv350B3Span14_32 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_32) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_32_6 (by decide +kernel)

private theorem valid_adv350B3Span14_32 : tree_adv350B3Span14_32.Valid model_adv350B3Span14_32 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_32_0_valid,leaf_adv350B3Span14_32_1_valid⟩,leaf_adv350B3Span14_32_2_valid⟩,leaf_adv350B3Span14_32_3_valid⟩,leaf_adv350B3Span14_32_4_valid⟩,leaf_adv350B3Span14_32_5_valid⟩,leaf_adv350B3Span14_32_6_valid⟩

theorem middlePrimal_replay_adv350B3Span14_32 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_32.orders model_adv350B3Span14_32.signs := by
    simpa only [model_adv350B3Span14_32,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_32.orders model_adv350B3Span14_32.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_32.orders model_adv350B3Span14_32.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_32.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_26_0_valid
    · exact cap_adv350B3Span14_26_3_valid
    · exact cap_adv350B3Span14_26_6_valid
    · exact cap_adv350B3Span14_26_7_valid
    · exact cap_adv350B3Span14_26_9_valid
    · exact cap_adv350B3Span14_26_5_valid
    · exact cap_adv350B3Span14_26_4_valid
    · exact cap_adv350B3Span14_26_8_valid
  have hExtra : model_adv350B3Span14_32.extra.eval (chartPoint p X)≤model_adv350B3Span14_32.extra.bound := by
    simp only [model_adv350B3Span14_32,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_32.signs i (model_adv350B3Span14_32.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_32 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_32,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_32 valid_adv350B3Span14_32
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_26 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_27 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_28 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_29 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_30 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_31 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_32 p ha hb X h

#print axioms solution
