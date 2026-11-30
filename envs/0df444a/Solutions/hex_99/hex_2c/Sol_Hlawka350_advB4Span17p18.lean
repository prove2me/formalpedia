-- Prove2me | solution 1 for Hlawka350.advB4Span17p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:31:55.020742+00:00
-- url     : https://prove2.me/submissions/87cbe42f-b122-4c36-9508-e2dc49903b0f

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_63_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_0_valid : cap_adv350B4Span17_63_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_1_valid : cap_adv350B4Span17_63_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_2_valid : cap_adv350B4Span17_63_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(635967/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_3_valid : cap_adv350B4Span17_63_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_4_valid : cap_adv350B4Span17_63_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(127741/20000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_5_valid : cap_adv350B4Span17_63_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(7456141/100000000:ℚ),(4030653/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_6_valid : cap_adv350B4Span17_63_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_6) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_7_valid : cap_adv350B4Span17_63_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_7) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_8_valid : cap_adv350B4Span17_63_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_8) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_9_valid : cap_adv350B4Span17_63_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_9) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_63_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_63_10_valid : cap_adv350B4Span17_63_10.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_63_10) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_63 : ChartReplay 64 53 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 6304657222805047417976818111348987214050545821287592872715256204809174679687338198207355079393760105265683841109616525393457669578261203128667178711506915889315988332436905062650603511862790730103806351315022725951359549829596303699401795729371733800282597845757418789064121022370576269461758685937499160865570192853798904416674854794481109575367498435130748528755519809991898304963259862170080889133789346802228131740104889033872064150675031188338623912066056245684964968572286341658716009429842518520954895592988764453968636919017043295437642794414075212120359836329596499200577064809650696865581569375072497351514316913091137164116142226494173392201559170032998598323808778383493652184666303724636956446448209165435643235780420070319715052580550137014152373870027276976064999159249469995504316329900913239959110750610831032180696724769894904240998026422164240214207087822120400692641698221970343245966665977223366514568124818208468286233730639359413980886505337872783066105858611082481455937509042252456318307691086401676464919901716437795434804981765630603650479257154253447944923753699533100333183354673270825561491155370879775688908832336747004719699719119360846158719638599860118263538715679307423826369296703319009106108631745731505251111193463343504771522308654493774318489469539129781705271492112286947950685903198022301807523533443394863098514203810477639728052 j.val
  caps := ![cap_adv350B4Span17_63_0,cap_adv350B4Span17_63_1,cap_adv350B4Span17_63_2,cap_adv350B4Span17_63_3,cap_adv350B4Span17_63_4,cap_adv350B4Span17_63_5,cap_adv350B4Span17_63_6,cap_adv350B4Span17_63_7,cap_adv350B4Span17_63_8,cap_adv350B4Span17_63_9,cap_adv350B4Span17_63_10]
  extra := asRow 0 0

private def leaf_adv350B4Span17_63_0 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4421601707641309417191506512760400483530779730677186015970075606373706883984291597374011120806099757490359260101095671708837514825387326613668605596595200054515336203439833078035132349264339261380977588633891721323317447309386009353394029465866370 (-2546327852483897259/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_1 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4370799642446148889174129730531161109778685890919822905071966864326364508084477522380417974317555995208748003828637053943318574109736600073102281527339003884014810297836192202893406923318368633371851191443976595158666359247518987759668669055033474 (-1258535882070167193/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_2 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4257082621040668500895677839875853424961459485462459041035455444539430985949173117365390456128479483743260372874952711406931149878310338694902951469979599835163563766284127679086142736183727023343306102834626927921066811024903334877445843600892034 (-24515840058373269/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_3 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4390238884084778618403184105423053410723306266891586847247817048947345007778813025795794116463567490110190208876484419757916162381083158267352929138538224513591412788642039460960656869908920260828430050131371225694108245295148280090516747408167040 (-252826652483293077/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_4 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4268947415034449047658534645253615165129781335970723093205810299375874227044483854472513732111753382814464888128848446958427790263020509748998400853733923767968373777791821310921868608342404958931328079071870721260016417712291867121027384719442050 (-1966733408126967/400000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_5 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4098135676329022731337569294744620509660370233645009463699840104571880385266811916752132149930645937087898574928381089035122237596732890285872659159036434922197997969912121492346029861919835189594611163521912813136550953351857752377321758573531266 (-590012282367448209/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_6 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4304551199958016751761970922040627600685065727045034633013266721224475535611702739613121738630294018442425985374634776181981862235504553766741881485438121536725185053471074735575225065845113003717038435079183047274419522327446209758782155502895234 (-2478920378314576833/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_7 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4312157607187667239909809372760777928347318593766115447877308531877711773077617511225369041861185858334601063511072760242765397792797624543304764767850841671198582609927463226739447675295265774573757966907745587055481311963499711572689570981625986 (-1241650411736300967/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_8 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4180761543672249672924830829808660145786677896086555962156120382340474100982346484498917249690533366551130965645770658314863929126113229373599734872676773610234409856240692104771155371856662865344782372436904274485628102207154192959271576057856130 (-48152639302764681/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_63_9 : ReplayLeaf 53 11 := (decodeReplayLeaf 16 4404892627208973907974899837029711033315278666423238925070462212572408759487681436909947109302236112629610163164512327573317288494238788815556022882165404305230895637209780724543132101173936794914746268025596067381773041685900250074342427578450050 (-2536705358110755651/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_63 : ChartTree 53 11 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.leaf leaf_adv350B4Span17_63_0)
                    (.leaf leaf_adv350B4Span17_63_1))
                  (.leaf leaf_adv350B4Span17_63_2))
                (.leaf leaf_adv350B4Span17_63_3))
              (.leaf leaf_adv350B4Span17_63_4))
            (.leaf leaf_adv350B4Span17_63_5))
          (.leaf leaf_adv350B4Span17_63_6))
        (.leaf leaf_adv350B4Span17_63_7))
      (.leaf leaf_adv350B4Span17_63_8))
    (.leaf leaf_adv350B4Span17_63_9)

private theorem support_adv350B4Span17_63 : ∀ j, ((model_adv350B4Span17_63.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_63_0_valid : leaf_adv350B4Span17_63_0.Valid model_adv350B4Span17_63 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B4Span17_63_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_1_valid : leaf_adv350B4Span17_63_1.Valid model_adv350B4Span17_63 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_63_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_2_valid : leaf_adv350B4Span17_63_2.Valid model_adv350B4Span17_63 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_63_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_3_valid : leaf_adv350B4Span17_63_3.Valid model_adv350B4Span17_63 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B4Span17_63_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_4_valid : leaf_adv350B4Span17_63_4.Valid model_adv350B4Span17_63 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B4Span17_63_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_5_valid : leaf_adv350B4Span17_63_5.Valid model_adv350B4Span17_63 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span17_63_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_6_valid : leaf_adv350B4Span17_63_6.Valid model_adv350B4Span17_63 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_63_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_7_valid : leaf_adv350B4Span17_63_7.Valid model_adv350B4Span17_63 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_63_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_8_valid : leaf_adv350B4Span17_63_8.Valid model_adv350B4Span17_63 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_63_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_63_9_valid : leaf_adv350B4Span17_63_9.Valid model_adv350B4Span17_63 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_63) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_63_9 (by decide +kernel)

private theorem valid_adv350B4Span17_63 : tree_adv350B4Span17_63.Valid model_adv350B4Span17_63 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_63_0_valid,leaf_adv350B4Span17_63_1_valid⟩,leaf_adv350B4Span17_63_2_valid⟩,leaf_adv350B4Span17_63_3_valid⟩,leaf_adv350B4Span17_63_4_valid⟩,leaf_adv350B4Span17_63_5_valid⟩,leaf_adv350B4Span17_63_6_valid⟩,leaf_adv350B4Span17_63_7_valid⟩,leaf_adv350B4Span17_63_8_valid⟩,leaf_adv350B4Span17_63_9_valid⟩

theorem middlePrimal_replay_adv350B4Span17_63 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_63.orders model_adv350B4Span17_63.signs := by
    simpa only [model_adv350B4Span17_63,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_63.orders model_adv350B4Span17_63.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_63.orders model_adv350B4Span17_63.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_63.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_63_0_valid
    · exact cap_adv350B4Span17_63_1_valid
    · exact cap_adv350B4Span17_63_2_valid
    · exact cap_adv350B4Span17_63_3_valid
    · exact cap_adv350B4Span17_63_4_valid
    · exact cap_adv350B4Span17_63_5_valid
    · exact cap_adv350B4Span17_63_6_valid
    · exact cap_adv350B4Span17_63_7_valid
    · exact cap_adv350B4Span17_63_8_valid
    · exact cap_adv350B4Span17_63_9_valid
    · exact cap_adv350B4Span17_63_10_valid
  have hExtra : model_adv350B4Span17_63.extra.eval (chartPoint p X)≤model_adv350B4Span17_63.extra.bound := by
    simp only [model_adv350B4Span17_63,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_63.signs i (model_adv350B4Span17_63.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_63 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_63,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_63 valid_adv350B4Span17_63
private def model_adv350B4Span17_64 : ChartReplay 64 27 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 361192099985902079771130492115490815373253999868977559341436122457183143878478680626076338424432795335643563291119020689340794139874768945879813260686678318040895499465103981755496360079207972849539919033389465703534170926141667268064057683987421770592121507191719875831386133553125762093333719290736321541995332460264530385697953956782460291309422538875504505711193463599282551979653253852542545490415242341695946853365942514100479117855753047516076804053424587952177340421761830299487513704829451715317910854766011415070748230916180233854295821689782521931704243369872253055434394923171495756907219122509592157582361211875465664244636595276996377847554614163385163547292677193583590508328091941484 j.val
  caps := ![cap_adv350B4Span17_63_0,cap_adv350B4Span17_63_7,cap_adv350B4Span17_63_10,cap_adv350B4Span17_63_8,cap_adv350B4Span17_63_9]
  extra := asRow 0 0

private def leaf_adv350B4Span17_64_0 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4417487725064742594594822262528155157578069961069800057171064019402009278395463774473487576829681950786142535840377389647692251305885787352036933021625969197542298619075865381601454459962772239121312185826426452586111654259679954118976002894041218 (-1271979345508970757/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_64_1 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4204351415919896165882353453391260634298846704902342597293521376605467784562689476213145675690449703932686631736356629335725252172876084028664943981955260462487136893529967430933861326060035589049987212742113588851311910997662831704274909934465154 (-2421216983398978389/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_64_2 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4264915324010135462690794934111561790727665621656154636641864194952024745431618196494756325722399889701862213715177629733404592490338519844788275761157297161647835082573318329491533462729881950577083517283805449602240929502521533488768751929888896 (-2456094716237962167/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_64_3 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4286568659003657804241669320815232136288838920916478261755898098200377162879049498749925265374710719144464822394889851689650152647145077351879391739759036602277969143763161118032985630079891895127454280488856751684843111524958425932851561046491266 (-2468564541745574883/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_64_4 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4134845361865056993366896145527174146318315347023569913236818773545920777578928435475890269365006135505825942096036942582377885797253267192489204547229125430959011791554405982377734099638695587529392482619082398968101828135358547396068619716804738 (-2381189592165454833/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_64_5 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4087319505745607140279130095803269542724993300978856946110818478389200982125250905995753386959652439643130925447913026374654670524479154384357058255415117585349741683179946124048426270175924053558289873388368765501555125550782797228465146852413570 (-23538202238055237/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_64_6 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4068011749016576078489362444637172199179740752038316453240633905724602639734432134047863326182402044928830151141579159449852263688501897302673373557038194241102981379079580944351893683584251729623577042528608442203347101046961950741972448580513922 (-2342701240163842833/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_64 : ChartTree 27 5 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_adv350B4Span17_64_0)
              (.leaf leaf_adv350B4Span17_64_1))
            (.leaf leaf_adv350B4Span17_64_2))
          (.leaf leaf_adv350B4Span17_64_3))
        (.leaf leaf_adv350B4Span17_64_4))
      (.leaf leaf_adv350B4Span17_64_5))
    (.leaf leaf_adv350B4Span17_64_6)

private theorem support_adv350B4Span17_64 : ∀ j, ((model_adv350B4Span17_64.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_64_0_valid : leaf_adv350B4Span17_64_0.Valid model_adv350B4Span17_64 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_adv350B4Span17_64_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_64_1_valid : leaf_adv350B4Span17_64_1.Valid model_adv350B4Span17_64 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B4Span17_64_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_64_2_valid : leaf_adv350B4Span17_64_2.Valid model_adv350B4Span17_64 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_64_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_64_3_valid : leaf_adv350B4Span17_64_3.Valid model_adv350B4Span17_64 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_64_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_64_4_valid : leaf_adv350B4Span17_64_4.Valid model_adv350B4Span17_64 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_64_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_64_5_valid : leaf_adv350B4Span17_64_5.Valid model_adv350B4Span17_64 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) leaf_adv350B4Span17_64_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_64_6_valid : leaf_adv350B4Span17_64_6.Valid model_adv350B4Span17_64 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_64) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B4Span17_64_6 (by decide +kernel)

private theorem valid_adv350B4Span17_64 : tree_adv350B4Span17_64.Valid model_adv350B4Span17_64 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_64_0_valid,leaf_adv350B4Span17_64_1_valid⟩,leaf_adv350B4Span17_64_2_valid⟩,leaf_adv350B4Span17_64_3_valid⟩,leaf_adv350B4Span17_64_4_valid⟩,leaf_adv350B4Span17_64_5_valid⟩,leaf_adv350B4Span17_64_6_valid⟩

theorem middlePrimal_replay_adv350B4Span17_64 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_64.orders model_adv350B4Span17_64.signs := by
    simpa only [model_adv350B4Span17_64,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_64.orders model_adv350B4Span17_64.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_64.orders model_adv350B4Span17_64.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_64.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_63_0_valid
    · exact cap_adv350B4Span17_63_7_valid
    · exact cap_adv350B4Span17_63_10_valid
    · exact cap_adv350B4Span17_63_8_valid
    · exact cap_adv350B4Span17_63_9_valid
  have hExtra : model_adv350B4Span17_64.extra.eval (chartPoint p X)≤model_adv350B4Span17_64.extra.bound := by
    simp only [model_adv350B4Span17_64,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_64.signs i (model_adv350B4Span17_64.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_64 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_64,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_64 valid_adv350B4Span17_64
private def cap_adv350B4Span17_65_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_65_1_valid : cap_adv350B4Span17_65_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_65_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_65_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_65_3_valid : cap_adv350B4Span17_65_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_65_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_65_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_65_5_valid : cap_adv350B4Span17_65_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_65_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_65_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_65_8_valid : cap_adv350B4Span17_65_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_65_8) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_65 : ChartReplay 64 76 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 209438248180523767130458627959377654748327889056679289273289914413107937635078434605120984391045064892905885834335728452480751296897103140016227097758161884627154261231143528859020521791433791457942226780639882307365605043536585103406033012274267682450988225927458157142036895370881382786323694466228174177549900025548721778718735506573307232933253825975425728337733735323819802710260078860432368312547655054386761221474451430144779870552365633443352588866704589983100092005807770765096965869086096852030933854230969033844569777232273638330500977029538182252828829373316989129999977646153255956127120122253878206804897116008325962186477662228230126749736601599026612581102592721313945455249040660848555173384498766531407126218126955768157188487644887230183906520217575450391375222026640296177451802364360729840041064168134831897479807877687557412108517896050410808103001147908050341141858370494267540112883839950484495369575349376012101527950439511519200409412066794863164948496997314905703302217843032044589266872793168633195009534070425968500186539182033259155882284424153990972071070238509075103046673791915124237929555602189775586902540991993075751281375391829145791315453840951411729544859639493391911211632379659627259221976973074577469578939502168528921928070292832967003413860313865109039035902246785258984080913848311726442614245355238125038392453077996876319423745883409670387812641828009890909254909245854424911501209768427700064542991229559743931904253401241795397375454241266033804219758729787620422707271932671626986233369910533922892193507010996112755695226897440409915984198600786243076240029682496050505880695853601289500655038509032622114116452872771400510425867729318623643870402579058623561993717047031128393611914564327670061051334736597713035487937205765175774152086177215265618080314542232928344753578539457047281925879347184605133008433444602460158554206024045907814049651888960891438773619582999118237793520578623184419415306084290753524353025 j.val
  caps := ![cap_adv350B4Span17_63_0,cap_adv350B4Span17_65_1,cap_adv350B4Span17_63_7,cap_adv350B4Span17_65_3,cap_adv350B4Span17_63_8,cap_adv350B4Span17_65_5,cap_adv350B4Span17_63_9,cap_adv350B4Span17_63_10,cap_adv350B4Span17_65_8]
  extra := asRow 0 0

private def leaf_adv350B4Span17_65_0 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4422683228326004845693853452737894406505343281106126566474936997224445505372774809670439188559479578917799594661492746368521874247260464256924236736434053121197696384643739274216109175092645548359196575093416579426629585897952459809671966691066112 (-636737676866819709/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_1 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4262494209644646913400615740114791254997200861721004365476979913002243274580664720848613348050023175038470164308498174676116296551998764244103038495030969407738801077529619611924219827633466110178426983024681947781272145730483626983358857954361600 (-245470044570021093/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_2 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4285742372199539092717183301323317720906983536270390990699398186382325414543067344549869364363743640741597272704372236431650899737451428030150712761527577676665594389789967104088155853946295551945133975195688875470771848153511520589378717196603522 (-493617744667562823/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_3 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4321269761473374555526956873625013136646451418577997280918945442170428020781862752954935260194197335653269050946452344069946424154101619000727938044449417870307992509582833096397694141586275814005057023377935182154839122437217833139507053985956097 (-2488548347228783283/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_4 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4287021224436357813410968975609226463034538909979103245475856908793276707935231646208225061539276145602896909590280931860001281224683467088244746767746094729585113764308412179201567163825110250378944276658223995696759635261472821426054497148579968 (-1234412582117586093/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_5 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4074576174803364625087554473573786225348512001833758873401239502575770135598711380757233359337067032757555476006462751455850507285488428409875470376939643054760366131004447420865815587960850851930834909501553703167143706787509577896154497736950021 (-127202586171665801289/25000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_6 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4353379741256495682474626713090561008286405187211625214796362022624412067660054713972532306343890999729321725628449665746777975454731733744781211499892697283442478370497993968779306268980394317188464361731124848517852364971219029931933027981754624 (-1253519963640707283/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_7 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4295669873578185578484835630997723069123138532328764234441456299505242428406806712856365700803714624787812227011599733786894773024842614386924866396053115116915676035559774841135550808287597844944353059502535437956955073447947663367561841811366017 (-24738057880002327/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_8 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3784318392135770830384637392903938728845518556476695355357047801706012473343135508887519166635366885224433092630901977934476279230353475464495119416408255607882536888923244268318042915458728519095226444199334737943290612939925016601251261293166849 (-25140376715071329/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_9 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3881095713578490841359446407544459519172276013657793317678431689692325693712135511291049593914454261157340269344399078809156310550372822643908073247496593158026480392655742220447579092236406060427454178170770808460722113297094792388197253512331521 (-1273817312745406862541/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_10 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 4036891526578904791856186326678105373294230837405799389346551667045181583342100192404606605308188096728677653709891021668167721919356790326435305169568598274749407543223120462197534850446873355917670025514810110050479503159313896539149825488912515 (-1267457293883287684623/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_11 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 2424103954849872686489998870101467672700928924634334957570295968339614327611999091188178202596056689380041604823189172221111594637812500816763444340612143423314534470280730212033916426217838499873117353970151415115435696296601904633236510392615173 (-508733252069556517851/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_65_12 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 1817968810139376050915137969343681276428369507860227363908660356456798658319682404760161604850263213436572460039309298546922442466880220870154544732501877701949166512050062648612485105475542227982264139320641416040960214018914343802438117222416645 (-1249712668211045088069/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_65 : ChartTree 76 9 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv350B4Span17_65_0)
            (.leaf leaf_adv350B4Span17_65_1))
          (.leaf leaf_adv350B4Span17_65_2))
        (.leaf leaf_adv350B4Span17_65_3))
      (.split 0 true
        (.leaf leaf_adv350B4Span17_65_4)
        (.leaf leaf_adv350B4Span17_65_5)))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B4Span17_65_6)
            (.leaf leaf_adv350B4Span17_65_7))
          (.leaf leaf_adv350B4Span17_65_8))
        (.leaf leaf_adv350B4Span17_65_9))
      (.split 0 true
        (.leaf leaf_adv350B4Span17_65_10)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_65_11)
          (.leaf leaf_adv350B4Span17_65_12))))

private theorem support_adv350B4Span17_65 : ∀ j, ((model_adv350B4Span17_65.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_65_0_valid : leaf_adv350B4Span17_65_0.Valid model_adv350B4Span17_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B4Span17_65_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_1_valid : leaf_adv350B4Span17_65_1.Valid model_adv350B4Span17_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B4Span17_65_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_2_valid : leaf_adv350B4Span17_65_2.Valid model_adv350B4Span17_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B4Span17_65_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_3_valid : leaf_adv350B4Span17_65_3.Valid model_adv350B4Span17_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_65_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_4_valid : leaf_adv350B4Span17_65_4.Valid model_adv350B4Span17_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350B4Span17_65_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_5_valid : leaf_adv350B4Span17_65_5.Valid model_adv350B4Span17_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv350B4Span17_65_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_6_valid : leaf_adv350B4Span17_65_6.Valid model_adv350B4Span17_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv350B4Span17_65_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_7_valid : leaf_adv350B4Span17_65_7.Valid model_adv350B4Span17_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B4Span17_65_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_8_valid : leaf_adv350B4Span17_65_8.Valid model_adv350B4Span17_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_65_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_9_valid : leaf_adv350B4Span17_65_9.Valid model_adv350B4Span17_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_adv350B4Span17_65_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_10_valid : leaf_adv350B4Span17_65_10.Valid model_adv350B4Span17_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv350B4Span17_65_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_11_valid : leaf_adv350B4Span17_65_11.Valid model_adv350B4Span17_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B4Span17_65_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_65_12_valid : leaf_adv350B4Span17_65_12.Valid model_adv350B4Span17_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B4Span17_65_12 (by decide +kernel)

private theorem valid_adv350B4Span17_65 : tree_adv350B4Span17_65.Valid model_adv350B4Span17_65 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B4Span17_65_0_valid,leaf_adv350B4Span17_65_1_valid⟩,leaf_adv350B4Span17_65_2_valid⟩,leaf_adv350B4Span17_65_3_valid⟩,⟨leaf_adv350B4Span17_65_4_valid,leaf_adv350B4Span17_65_5_valid⟩⟩,⟨⟨⟨⟨leaf_adv350B4Span17_65_6_valid,leaf_adv350B4Span17_65_7_valid⟩,leaf_adv350B4Span17_65_8_valid⟩,leaf_adv350B4Span17_65_9_valid⟩,⟨leaf_adv350B4Span17_65_10_valid,⟨leaf_adv350B4Span17_65_11_valid,leaf_adv350B4Span17_65_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_65 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_65.orders model_adv350B4Span17_65.signs := by
    simpa only [model_adv350B4Span17_65,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_65.orders model_adv350B4Span17_65.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_65.orders model_adv350B4Span17_65.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_65.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_63_0_valid
    · exact cap_adv350B4Span17_65_1_valid
    · exact cap_adv350B4Span17_63_7_valid
    · exact cap_adv350B4Span17_65_3_valid
    · exact cap_adv350B4Span17_63_8_valid
    · exact cap_adv350B4Span17_65_5_valid
    · exact cap_adv350B4Span17_63_9_valid
    · exact cap_adv350B4Span17_63_10_valid
    · exact cap_adv350B4Span17_65_8_valid
  have hExtra : model_adv350B4Span17_65.extra.eval (chartPoint p X)≤model_adv350B4Span17_65.extra.bound := by
    simp only [model_adv350B4Span17_65,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_65.signs i (model_adv350B4Span17_65.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_65 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_65,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_65 valid_adv350B4Span17_65
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_63 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_64 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_65 p ha hb X h

#print axioms solution
