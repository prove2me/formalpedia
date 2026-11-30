-- Prove2me | solution 1 for Hlawka350.advB3Span14p8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:32.861723+00:00
-- url     : https://prove2.me/submissions/5f8adab5-ad44-4719-80ba-6684e5703de1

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
private def cap_adv350B3Span14_9_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_0_valid : cap_adv350B3Span14_9_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_1_valid : cap_adv350B3Span14_9_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_2_valid : cap_adv350B3Span14_9_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(7794571/100000000:ℚ),(21583/3125000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_3_valid : cap_adv350B3Span14_9_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_3) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_4_valid : cap_adv350B3Span14_9_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_5_valid : cap_adv350B3Span14_9_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_6_valid : cap_adv350B3Span14_9_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_6) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_7_valid : cap_adv350B3Span14_9_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_7) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_8_valid : cap_adv350B3Span14_9_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_8) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_9_valid : cap_adv350B3Span14_9_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_9_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_9_10_valid : cap_adv350B3Span14_9_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_9_10) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_9 : ChartReplay 64 53 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 918675149571274233435711808751726222569118089225470470523577581888741938020124777726981169031597069626756228905964141745634209370328344734124958624246832692114277684224291575399073272950248696124160549268462909710482594819500938650203079353194941798951622950289106456175286714392855447281100605779064025091178819243201527798175007489034637397069983388902300403871940809644269023179852726648951137896097067861524744742682106825687545177599917874421089438509621088715345458798355504437086889361805644703570876565248487435925633912747708964473385544425046724862310278837331597205509464472181143232052198764545480719066629576007153353384046006856953753899356713727126787230191830960956530061351582069761282846018228981571197238666196720072461783379698023297631656008968306743765647978754360381709008936737911537240259510856511039862020515109382968637019173062099116905688423426980045709511365233730117911629055172541332087796262066768737120646830606333427671804885249393692553906252622741567245830567910160485264617841194928883208943373243429165761579979797647736751315339727370399329651046866660799387846207167749964619923060779297934494810336005194616543796583637587764227159003618735949835204631082040344373815699793763058050278847692210572510494704127845252308640179719460865090359550049131135319660882541360629028758372064358438581226334546731263843311421683623891323422 j.val
  caps := ![cap_adv350B3Span14_9_0,cap_adv350B3Span14_9_1,cap_adv350B3Span14_9_2,cap_adv350B3Span14_9_3,cap_adv350B3Span14_9_4,cap_adv350B3Span14_9_5,cap_adv350B3Span14_9_6,cap_adv350B3Span14_9_7,cap_adv350B3Span14_9_8,cap_adv350B3Span14_9_9,cap_adv350B3Span14_9_10]
  extra := asRow 0 0

private def leaf_adv350B3Span14_9_0 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4319409411493532331737786685267018578984286268310122218535471752901504883227668679900381267132861290487949994761464757007722606160451621735794107298546824954585979693863745064483034712679069393939647084964783410681923701551139589005829307288371330 (-1243738480354482201/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_1 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4311915683289024577060326975965751861708002715509910679580263335157427922443135030907129474915803860716474158666429625026755573037011554675148050278004773405898285652602550696714022892830087372434519404199407190919868946743828089285690855073316994 (-77598796297590921/15625000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_2 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4159100498787040243126033450280644223914422850457199243683571170878709771176672656296400898879720132711290846296982679528632170121181678251614449958960241120777101376935863231469696590624417565096502121129280807952520343600682698329446913817731202 (-1197578845249664421/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_3 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4149277471650152847228198177855263847273729745596336668335402007438565604843538204182450192239896085691608016385811603647020584101816821793246459303431137539489730637323062460354993803209615220550429410996372557795358896591563111854042118125887618 (-597375196837251777/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_4 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4260008785405585562617282700882345016351410806972664655181711692586362691792960547876252506556670299393880391265252980354468316627513140158374597239021696673572918695444326636729503627999433111933581490183580794308914706173834491397387983278563458 (-1226634578470414479/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_5 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4251261861191666703326766700070639822861600608834203760267908215564528476316082245635024120191292809164210566563598648913149375753772091610099361909420578391185080417539780584875328831549374798283813987739023525433669699149742334665067250293788802 (-2448231965972804211/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_6 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 3986090164650891204383417279902179883341889167518471643146145249448551522853380693979559106022716079211529286323119008131604277544271797295178836068912004708226528878810971675321063164891146227236177901912491439778466335920915534618604046450721030 (-2459266199596840521/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_7 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 3963597415199837318371293691115039224763176491561275520828616009127528356247849148152252393219223255417218467865830889773305363920050529558880789526227241275447140646622697355127002353616658217499449334742758654801108344817966872293389543154970754 (-77593028796876357/15625000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_8 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4092576193248677725735091034249657358554235041652664621202278404367800047702172193670398099046666280425059354254330576698371846508349304545927557836377741440855467789081434678146751922863320204248263596734719217320929736390726341446077242363699329 (-606668077250875719/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_9_9 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 3390335425361848095218812791505807301878032356943307460287908199851841501585723356603220463947022144184184844147972959799163500183768699779467710615099555566899046853571285826829386949430127171683357269627163111667573158939326869886757958205341962 (-2490849160137721221/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_9 : ChartTree 53 11 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 1 true
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv350B3Span14_9_0)
                (.leaf leaf_adv350B3Span14_9_1))
              (.leaf leaf_adv350B3Span14_9_2))
            (.leaf leaf_adv350B3Span14_9_3))
          (.leaf leaf_adv350B3Span14_9_4))
        (.split 0 false
          (.leaf leaf_adv350B3Span14_9_5)
          (.leaf leaf_adv350B3Span14_9_6)))
      (.leaf leaf_adv350B3Span14_9_7))
    (.split 0 false
      (.leaf leaf_adv350B3Span14_9_8)
      (.leaf leaf_adv350B3Span14_9_9))

private theorem support_adv350B3Span14_9 : ∀ j, ((model_adv350B3Span14_9.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_9_0_valid : leaf_adv350B3Span14_9_0.Valid model_adv350B3Span14_9 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B3Span14_9_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_1_valid : leaf_adv350B3Span14_9_1.Valid model_adv350B3Span14_9 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_9_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_2_valid : leaf_adv350B3Span14_9_2.Valid model_adv350B3Span14_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B3Span14_9_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_3_valid : leaf_adv350B3Span14_9_3.Valid model_adv350B3Span14_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_9_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_4_valid : leaf_adv350B3Span14_9_4.Valid model_adv350B3Span14_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B3Span14_9_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_5_valid : leaf_adv350B3Span14_9_5.Valid model_adv350B3Span14_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B3Span14_9_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_6_valid : leaf_adv350B3Span14_9_6.Valid model_adv350B3Span14_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B3Span14_9_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_7_valid : leaf_adv350B3Span14_9_7.Valid model_adv350B3Span14_9 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350B3Span14_9_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_8_valid : leaf_adv350B3Span14_9_8.Valid model_adv350B3Span14_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv350B3Span14_9_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_9_9_valid : leaf_adv350B3Span14_9_9.Valid model_adv350B3Span14_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_adv350B3Span14_9_9 (by decide +kernel)

private theorem valid_adv350B3Span14_9 : tree_adv350B3Span14_9.Valid model_adv350B3Span14_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_9_0_valid,leaf_adv350B3Span14_9_1_valid⟩,leaf_adv350B3Span14_9_2_valid⟩,leaf_adv350B3Span14_9_3_valid⟩,leaf_adv350B3Span14_9_4_valid⟩,⟨leaf_adv350B3Span14_9_5_valid,leaf_adv350B3Span14_9_6_valid⟩⟩,leaf_adv350B3Span14_9_7_valid⟩,⟨leaf_adv350B3Span14_9_8_valid,leaf_adv350B3Span14_9_9_valid⟩⟩

theorem middlePrimal_replay_adv350B3Span14_9 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_9.orders model_adv350B3Span14_9.signs := by
    simpa only [model_adv350B3Span14_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_9.orders model_adv350B3Span14_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_9.orders model_adv350B3Span14_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_9.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_9_0_valid
    · exact cap_adv350B3Span14_9_1_valid
    · exact cap_adv350B3Span14_9_2_valid
    · exact cap_adv350B3Span14_9_3_valid
    · exact cap_adv350B3Span14_9_4_valid
    · exact cap_adv350B3Span14_9_5_valid
    · exact cap_adv350B3Span14_9_6_valid
    · exact cap_adv350B3Span14_9_7_valid
    · exact cap_adv350B3Span14_9_8_valid
    · exact cap_adv350B3Span14_9_9_valid
    · exact cap_adv350B3Span14_9_10_valid
  have hExtra : model_adv350B3Span14_9.extra.eval (chartPoint p X)≤model_adv350B3Span14_9.extra.bound := by
    simp only [model_adv350B3Span14_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_9.signs i (model_adv350B3Span14_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_9 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_9 valid_adv350B3Span14_9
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
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_9 p ha hb X h

#print axioms solution
