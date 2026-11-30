-- Prove2me | solution 1 for Hlawka320.advB1Span2p54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:22:26.102113+00:00
-- url     : https://prove2.me/submissions/0777b43a-2ae0-46a9-a439-d4f07af322b5

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225701506607, 10225701506610), (10452934532226, 10452934532229), (10681686027537, 10681686027540),
  (10911943248178, 10911943248181), (11143693743223, 11143693743226), (11376925344253, 11376925344256), (11611626154994, 11611626154997),
  (11847784541467, 11847784541470), (12085389122630, 12085389122633), (12324428761483, 12324428761486), (12564892556591, 12564892556594),
  (12806769834023, 12806769834026), (13050050139661, 13050050139664), (13294723231870, 13294723231873), (13540779074502, 13540779074505),
  (13788207830218, 13788207830221), (14036999854103, 14036999854106), (14287145687573, 14287145687576), (14538636052532, 14538636052535),
  (14791461845797, 14791461845800), (15045614133744, 15045614133747), (15301084147195, 15301084147198), (15557863276501, 15557863276504),
  (15815943066841, 15815943066844), (16075315213700, 16075315213703), (16335971558540, 16335971558543), (16597904084630, 16597904084633),
  (16861104913051, 16861104913054), (17125566298847, 17125566298850), (17391280627332, 17391280627335), (17658240410529, 17658240410532),
  (17926438283750, 17926438283753), (18195867002297, 18195867002300), (18466519438290, 18466519438293), (18738388577606, 18738388577609),
  (19011467516930, 19011467516933), (19285749460913, 19285749460916), (19561227719428, 19561227719431), (19837895704921, 19837895704924),
  (20115746929860, 20115746929863), (20394775004261, 20394775004264), (20674973633309, 20674973633312), (20956336615054, 20956336615057),
  (21238857838180, 21238857838183), (21522531279856, 21522531279859), (21807351003652, 21807351003655), (22093311157522, 22093311157525),
  (22380405971857, 22380405971860), (22668629757593, 22668629757596), (22957976904383, 22957976904386), (23248441878828, 23248441878831),
  (23540019222758, 23540019222761), (23832703551568, 23832703551571), (24126489552607, 24126489552610), (24421371983613, 24421371983616),
  (24717345671194, 24717345671197), (25014405509358, 25014405509361), (25312546458081, 25312546458084), (25611763541925, 25611763541928),
  (25912051848687, 25912051848690), (26213406528089, 26213406528092), (26515822790515, 26515822790518), (26819295905769, 26819295905772),
  (27123821201876, 27123821201879)
]

def supportGridAdverse375BLower320B1Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B1Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span2N64 : supportGridAdverse375BLower320B1Span2N64.Valid (131/91:ℚ) (131/91:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span2p54_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_0_valid : cap_adv320B1Span2p54_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_1_valid : cap_adv320B1Span2p54_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_2_valid : cap_adv320B1Span2p54_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_3_valid : cap_adv320B1Span2p54_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_4_valid : cap_adv320B1Span2p54_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_5_valid : cap_adv320B1Span2p54_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_6_valid : cap_adv320B1Span2p54_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_7_valid : cap_adv320B1Span2p54_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_8_valid : cap_adv320B1Span2p54_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_9_valid : cap_adv320B1Span2p54_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_0_10_valid : cap_adv320B1Span2p54_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p54_0 : ChartReplay 64 46 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 24833365172290648878597330102384790084881548148553443123235080767536110848231233844162414911879108039892824600639573404488456320778561443724536919588077610837478497786101864125104832712212742159591927320114349190687781243216509646272976437933262434592854431761168925408385285232030801778323911643623146756138927422411292518588023803468442123348639140886158297606243746139586394557147420172721519686860041748663606995837480603502129410746528186283493084910362667747341281553068833961996720201150838119495073735295998378900185803472598416995312985054239788490253932157679980192164657920617241252009029491765936196713556435892810455540576003441761697401648004887751809917064606669105343488833308931708402025424928093915823364656577623753486568018496406819916621158706524942818209065082825263442313827913864138587247024993049329287709086671081887397446205545485829949930381498482665064434434963073508941386869737181312310852785635557806647021437797426343909870656489265130154023452055318137873944382245453232145763217856027865836419986086778497866295207342799981736848321432863679827823250586680313387799247210538508430987049529425981305557410292786774703212942329264734539204749561126968904626 j.val
  caps := ![cap_adv320B1Span2p54_0_0,cap_adv320B1Span2p54_0_1,cap_adv320B1Span2p54_0_2,cap_adv320B1Span2p54_0_3,cap_adv320B1Span2p54_0_4,cap_adv320B1Span2p54_0_5,cap_adv320B1Span2p54_0_6,cap_adv320B1Span2p54_0_7,cap_adv320B1Span2p54_0_8,cap_adv320B1Span2p54_0_9,cap_adv320B1Span2p54_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span2p54_0_0 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3546819788993250701313289438781696782082403385575736360678732149186745982358706838924812080191002223529596127764410406617535960760335762982734965598946000555208291392555652364094298028052237047916162650833784964074925555060514365847682017992437890 (-204255530034829351341/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_1 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3474663928515420806030706880005068723356080831772057783713322833357580693549676694325403559574194146637071979766098280871434444613451622877737012081020694802521220766041101662466486715821782857956271398781380932507042972699361313986280348460765314 (-50025049325063085831/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_2 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3451009564065681461911429956564108665340398785243306363688907615680152452121866056752818075128408113966700380931390434875882938437227397219646498879802542017555430950281693311879114903220536119217072949205660324551072650120144814227085236702572674 (-993689876549496485241/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_3 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3520905618824049987594705230878787255786249224722498100632185534087297893774724992588986547884350600528448453441016830724688641668898953978840432225098618615360794051692888153084647586075989439168218734831253595604116777124093797801343259644530818 (-2027631750853397776587/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_4 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3347823759814336592829986921411976891737237185140559834127147721330851602914069394751858259530835090445094270168791948448918325128570884274673541994977198604619611389858533288414080850815001437942804104749491785068026352254827090115592983601311872 (-385591354566615513/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_5 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 2977549022544243453859056366604512373448146195634318199632959462601257967681707032140867432179229837797345840424336469963351683850709081873327915379214502287191562123723799193114666148928493507084290481321229914340574487783940457234433919939031170 (-428680409781468153/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_6 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3274858152333813537311968668743933961266891794644375226032596693275773737569263671742560766720852207311529816523769433710321837005958240177916986658524542086980557873716560396603647389448300412711870832829619192122153145022541359952780431928111234 (-999711084006051556011/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_7 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3541905905154051567991695875054552990367957097593051407433199674161491620027580780284703659192617889610939163103053055104072485467696009695748417431296030919976237099223797154078373724799646766529059643411239150381865915232090151073693953525444738 (-2039725521441309453/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_8 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3425610055213586628092459379903457413585312100772471040219488742856316851985489573706501140866786287384439106450616447930214124589578946269074859973469021320805995162014294125251603338902884668759541496821028100293574132630892441873668629732642946 (-986376318685302159/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_0_9 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3514204081990485820114824873431829383839643643080749870195851443805836644542553631201596529147421404574575096283892585363035182023101876323677499157105123587580058739884815400356394136894708674228565514957956408796511821078531563803602944797864066 (-5059431281249553/1250000000000000:ℚ) true)

private def tree_adv320B1Span2p54_0 : ChartTree 46 11 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.leaf leaf_adv320B1Span2p54_0_0)
                    (.leaf leaf_adv320B1Span2p54_0_1))
                  (.leaf leaf_adv320B1Span2p54_0_2))
                (.leaf leaf_adv320B1Span2p54_0_3))
              (.leaf leaf_adv320B1Span2p54_0_4))
            (.leaf leaf_adv320B1Span2p54_0_5))
          (.leaf leaf_adv320B1Span2p54_0_6))
        (.leaf leaf_adv320B1Span2p54_0_7))
      (.leaf leaf_adv320B1Span2p54_0_8))
    (.leaf leaf_adv320B1Span2p54_0_9)

private theorem support_adv320B1Span2p54_0 : ∀ j, ((model_adv320B1Span2p54_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p54_0_0_valid : leaf_adv320B1Span2p54_0_0.Valid model_adv320B1Span2p54_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span2p54_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_1_valid : leaf_adv320B1Span2p54_0_1.Valid model_adv320B1Span2p54_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p54_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_2_valid : leaf_adv320B1Span2p54_0_2.Valid model_adv320B1Span2p54_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span2p54_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_3_valid : leaf_adv320B1Span2p54_0_3.Valid model_adv320B1Span2p54_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span2p54_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_4_valid : leaf_adv320B1Span2p54_0_4.Valid model_adv320B1Span2p54_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p54_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_5_valid : leaf_adv320B1Span2p54_0_5.Valid model_adv320B1Span2p54_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span2p54_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_6_valid : leaf_adv320B1Span2p54_0_6.Valid model_adv320B1Span2p54_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span2p54_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_7_valid : leaf_adv320B1Span2p54_0_7.Valid model_adv320B1Span2p54_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p54_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_8_valid : leaf_adv320B1Span2p54_0_8.Valid model_adv320B1Span2p54_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p54_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_0_9_valid : leaf_adv320B1Span2p54_0_9.Valid model_adv320B1Span2p54_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span2p54_0_9 (by decide +kernel)

private theorem valid_adv320B1Span2p54_0 : tree_adv320B1Span2p54_0.Valid model_adv320B1Span2p54_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p54_0_0_valid,leaf_adv320B1Span2p54_0_1_valid⟩,leaf_adv320B1Span2p54_0_2_valid⟩,leaf_adv320B1Span2p54_0_3_valid⟩,leaf_adv320B1Span2p54_0_4_valid⟩,leaf_adv320B1Span2p54_0_5_valid⟩,leaf_adv320B1Span2p54_0_6_valid⟩,leaf_adv320B1Span2p54_0_7_valid⟩,leaf_adv320B1Span2p54_0_8_valid⟩,leaf_adv320B1Span2p54_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span2p54_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p54_0.orders model_adv320B1Span2p54_0.signs := by
    simpa only [model_adv320B1Span2p54_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p54_0.orders model_adv320B1Span2p54_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p54_0.orders model_adv320B1Span2p54_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p54_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p54_0_0_valid
    · exact cap_adv320B1Span2p54_0_1_valid
    · exact cap_adv320B1Span2p54_0_2_valid
    · exact cap_adv320B1Span2p54_0_3_valid
    · exact cap_adv320B1Span2p54_0_4_valid
    · exact cap_adv320B1Span2p54_0_5_valid
    · exact cap_adv320B1Span2p54_0_6_valid
    · exact cap_adv320B1Span2p54_0_7_valid
    · exact cap_adv320B1Span2p54_0_8_valid
    · exact cap_adv320B1Span2p54_0_9_valid
    · exact cap_adv320B1Span2p54_0_10_valid
  have hExtra : model_adv320B1Span2p54_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p54_0.extra.bound := by
    simp only [model_adv320B1Span2p54_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p54_0.signs i (model_adv320B1Span2p54_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p54_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p54_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p54_0 valid_adv320B1Span2p54_0
private def cap_adv320B1Span2p54_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_1_valid : cap_adv320B1Span2p54_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_2_valid : cap_adv320B1Span2p54_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_3_valid : cap_adv320B1Span2p54_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_4_valid : cap_adv320B1Span2p54_1_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_7_valid : cap_adv320B1Span2p54_1_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_7) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_14_valid : cap_adv320B1Span2p54_1_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_14) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_15 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_15_valid : cap_adv320B1Span2p54_1_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_15) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_17_valid : cap_adv320B1Span2p54_1_17.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_17) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_18 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_18_valid : cap_adv320B1Span2p54_1_18.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_18) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_19 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_19_valid : cap_adv320B1Span2p54_1_19.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_19) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_20 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_20_valid : cap_adv320B1Span2p54_1_20.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_20) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_21 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_21_valid : cap_adv320B1Span2p54_1_21.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_21) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_22 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_22_valid : cap_adv320B1Span2p54_1_22.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_22) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_23 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_23_valid : cap_adv320B1Span2p54_1_23.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_23) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_24 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789355294623/1250000000000:ℚ),(2500907/5000000:ℚ),(5028893/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_24_valid : cap_adv320B1Span2p54_1_24.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_24) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p54_1_25 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2595058389539/5000000000000:ℚ),(45079473/100000000:ℚ),(45079473/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p54_1_25_valid : cap_adv320B1Span2p54_1_25.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p54_1_25) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p54_1 : ChartReplay 64 199 26 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 4030681981618363217114024553794102432999677259012864956491153173804899700105522970911552504058583266022306367309717417138708152745291978824118245004463851303324655242447427353554606507678451401285791926524494550277939099768039790633693272374221600164681018872066895801967350844662329016174156806628129783121760891203096367167619396409996120008580635310235431552584847018381376135499233115114432178860999715207849918849632404078811001628046713276261231002167448236425184907501056345642713341939940764862620669954536257312872069339722152150920198751997584655254713076279583693191103091767187632458635556442816835819972705361217392118783048621825826090310077194517003584525365019036641837316914288404389063950464041769702067957989354265867647432599325454138444831199039647827733425186511465169023604447452095059511150435371894487493257842513902442930940453636842796807285949300536816660160896636451374765866907078652327008169836384280327736108099221518220163669066903289673476082503238900074381395847322827768016247643705740757882260009501414594126659565566917877438936812452142271970046378103413931972420470854860454680303805114425531180602511337650519408411084778073807867016760077820547419924545522809282026089105687432170200757313168237134982849899333055786772181958219867330490879775381163013910103553293254165696730239835493813384717588064604570819049473699112547800117760268267327954520865662859817745937535073838166860627422392258587196188782664131650569329373946234482175213589700624062247795651063189041373798275906482504017315146728825314775967418645300674180938402665529605185103877233048871856989494501316575134966369719050273064217902442473745051531571780665256709699119417148447269854142612731960339259193477650197078024309137670328542686339410482720135330335317395464694257395261707535426602206708984909690816777584068751357947059889699713253302370846398529965553638820671554451210308127832890236724022844550547443032835580384295827510534946690401875164439650610958916092520747886201094831453153718559048030913979821086935368248932511218230062739224283085572711362662647962958918551407732642691837804863267321116817075587109788995109183834801647715497229343220930951553618558819268287659469531640758611305077959585710565680103411934811308971424169188218928554272817621841741328442834187302167999861914799093521872026461126345351642325076146068832821273082082767819382195152657567109682547935502540770561242785933797867697248974985626659074095124895250813532726819991974687329157316462060863864643391022570800843278285930347344588455177402721482564389457908199587969150896075405009458379303893425594965241839401772521852270091272030528633435451367086687210197562903373653733743506552715765621948970341556902605108470692066766393815579219462100884022130242954540278681665707718442933600605157653220758265849389493664040990613622167188940610466434772290759483130520291173124105431925020934867500014891030767906851711933262557800029980086791862903446046773690931200397289590337832927235834284147891745370909681514067839628297227845835781413415599026154838907969372634097113693969011462982400176262603001522788639283728533782740038823727756232048706899076628196140016104104406848990717141168479501636554031896713546830904305478074760610412166678866104367391540193160633031853482444529063850577058653560156246896698348185723529554406321962021014877429059834917725630124989113021846332421694627869775925348865340089664967816982721123946280344660513243063814851408469987707711028393869325756393488012312785541024167037224675578061975817119593589202831362044368719349645738903890134932936685153927867183189851709123929761729516287863008820641744364874488082956580752794029889116007870571374313351224981044397598541452593609517159020139011765488277071032976661919053256328817895702966367199912107591650230624418394767001514143112769191837314615740193591488737724983869933747461472291510927765092160965813879314504710050144946544910756595453252011329866946175507100049554788443788148861713918728599619193692147926730040751454536035050554085454243201908520876584096921438244781639579451780524782837814358949999002542130865195554780891204841878537103031993164011656080519080960452734115847645440416627184482308074549255326327947111476945396367309752229430250523145782909346735191947581964917701240528628890779905555383923341558235565300285423479846665664444008361839135115641672620442361212074113787464242805723115881329008074068625739053363864325114580790494257672347056608339213279837084236958324246853520140587492455892487651470830750762921534432243259518881101341910869983802451025178086589909810022493869585056851461904779495712273735324193985023098648840404585687209283310064485223701868491652588786111264833590977006408192504810998574282670718731338837449854821114852818559316988422502977939602855668116144481292680996342528684591949160837291201318675288199561499858759915195927868421016301807654563564940423813190235942943998319510458098686711916792741462725314509393684676962136308028699161314799922600657626795778242444620750845336543377795714378239569716498059011918748264078262195764733886920855356277207439629557654509085372069196833897751 j.val
  caps := ![cap_adv320B1Span2p54_0_0,cap_adv320B1Span2p54_1_1,cap_adv320B1Span2p54_1_2,cap_adv320B1Span2p54_1_3,cap_adv320B1Span2p54_1_4,cap_adv320B1Span2p54_0_1,cap_adv320B1Span2p54_0_3,cap_adv320B1Span2p54_1_7,cap_adv320B1Span2p54_0_4,cap_adv320B1Span2p54_0_2,cap_adv320B1Span2p54_0_6,cap_adv320B1Span2p54_0_5,cap_adv320B1Span2p54_0_7,cap_adv320B1Span2p54_0_8,cap_adv320B1Span2p54_1_14,cap_adv320B1Span2p54_1_15,cap_adv320B1Span2p54_0_9,cap_adv320B1Span2p54_1_17,cap_adv320B1Span2p54_1_18,cap_adv320B1Span2p54_1_19,cap_adv320B1Span2p54_1_20,cap_adv320B1Span2p54_1_21,cap_adv320B1Span2p54_1_22,cap_adv320B1Span2p54_1_23,cap_adv320B1Span2p54_1_24,cap_adv320B1Span2p54_1_25]
  extra := asRow 0 0

private def leaf_adv320B1Span2p54_1_0 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3547457730436571678262111242300069033802273181835864949802217836248444550323915419284906922450045272809645720884966676653201720244281995671394636898031091633978656994844090920821379620273788306654134167332490344081447702616885192555597232583999616 (-2042922721158409671/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_1 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3542809421109706861140203763776940200460964199728416361073481030005808308924026680937320949908704099339499695399793976946110532983674250022681183365524001761997907098133939441581253097544517352894345134240114652936188315668498559663372158832222336 (-2040245811319315779/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_2 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3542375895983844870053580320600126268439741036448687266708719784031888786919616227766452488427093607380048657194968655875929438667401800985470943400053436302261613822810649602796364255720688067246063240296523916238219039925212909691782913088499840 (-40799922860074749/10000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_3 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3500340472529655722566896400188249982576539373808963648447167506714231234432325740549379802002556202361508255361037065127156495711010418248187764087229115210342273078076709068788937118987589656656807640070236510770903231060556858042080857453609090 (-201578864088627033/50000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_4 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3537593991945940103234778007188276757315920121117363322407764269866384039409340773709474935060574373934701109166711450624809143569574656596051757205687281135095667887996860554017344414561013620549072861638749375108182665485584869474582962551050368 (-20372423208806583/5000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_5 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3533864071372548032472958247758758623163661191292088311413725310757491732883972715490592231695010903011059924933357518867282183389585730670535080385235973840981455767249487330002959815533325411605787780299055877926029730630288121078983477605326978 (-2035094326387160914767/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_6 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3536284768987133900039237011098589956196998844357317418356498272284964667887979534780197184427207976638596545695682647416570697560849881399434454627438756324672832618530785626708608360504155600932114324118632666001903853607025932445903992874471552 (-40729767183528932811/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_7 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3307941245473232778916622573393233903990027334997702341342687221219119270553921907323259208389094191194242919615861655838961485836891135806379880899029165095370227051801224148743319974254795651392806458471248231454712609756410675281334465555734656 (-952494538825745109/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_8 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2964356251801065290537754109614280442705578310346838792133288706073223963486842367314261682995869445032318398721539459858778818857801009559523809621762536978394923212445860599119567246821025623530171531951873503830947530444046414540646690590515330 (-1707124195754198553/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_9 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3397498904523408771107925483147079105476882300595982467254696373603569431367175976511870044384901519068999851746020254238884682505271425488717651140510178155615808639800034064845366951879186451237124530466879585502148008480270920179315185875386502 (-4891409780136387/1250000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_10 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3503457977652478170720515977781664182581955319397984910511428808424824603076708792994339270647886935038304280432648216678527201664323828065151568915607586798726501060010961963721472011734033228061485970773223865351648566821800572214045539495075970 (-403516791647702547/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_11 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3531992703540732740166960525742692175628139304355498132018772380364857694982626849298905146200851145007730864167570150513840431305365854528159510623178421288149508595940514983786147588867487104994025380651889085012225999728175778066401963586949250 (-2034016656604794759/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_12 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3479709245170355118654132646585685902653183293932311402383238817941717982711490231278027349262376455909064295915803381691198876778007210255604248079437446720587705362441595796423562824350918606637431531726109490426957873422143693605054987922235522 (-1001953714347511197/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_13 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3453267338124495970500293871280054250686035434493769599836030479461982971341116874169556774795657830797669860327782810927124699332706643451395557657841325695237035130839531442392132541550201093193000954800414377605533932856406178330986069955747970 (-397736001839069943951/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_14 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3536912057235521129782525328714964405645064046460767131701377826422045212757203484093153442421068189698986008117474535356441042629438936813931856137780281615279122755788681579033197938343142285056156423184170661702632708781721002618094860985336080 (-254606201003693155449/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_15 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3444661458043991041210514262592395730676464142584487371820376631128057905144000446299431003075434684155199194936934910394118761253040471058195625838767811569318821023622058133034923219523596876229979176259274463742004358172604894346618215825232002 (-1983724018534201941/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_16 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3450028845005420436524965737568484600204399821782917127789610154203172134640397594385485838087275345873431230380282251555203431001140930472665355426302579094457203611936366389720138872450458680527515122513689287406951081595122057518804638477025809 (-49670375697158139/12500000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_17 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3445083183909939511799858060639983912832021034468994052493983459126883817107176561589400217940652829028406508183032562432370468637212729939341538517708604850272285207870807405628327429653651444036069111361844140301109014203462303881646358920446481 (-99198344446332367971/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_18 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3213139766104087359757867354529121081710127323723540928360102095125806861204289871616096624329705438465479630304348729654492068737987902532469508835831558574022128582414704505485291283828964012775347312110352822608075396714318342963931514859053186 (-2023115922269438167851/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_19 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2978958448048062266708622942531440272529136471915512560879029711839879124236237599758128483982395241071497614162292330948884360812086955079196060558302643560237661843578434668704097447015058861038902098390013422759655772500867058742047783970902146 (-1021139812973193084957/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_20 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3515894710165465914774983363828667616169260919902174545634207181424926414076302899107951279624208930103703271728379996875832040833168959711732414404679990831904325032187973027090141509540949898167681187207464570359071399079417193967221131181428866 (-253384508718985281/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_21 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 1922622254786169795703242074157689094080586787838883984098988323342336001543792233464312565772074162904378766097818903707940531377560511017141549349046197518834848921743839308747160595507477437353815144121899551593540884536035882974541100302053506 (-40310645543091687297/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_22 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2265537816274979556599354913892182874326011890867370626548617899840110497790669977150625305868206105525178126003395321807602123135126813169341508174390084763639855599052922798749074480202582623162590424761839903076279116444974527994892455080644738 (-2041991721272123502567/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_23 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 3154338714329540709238891248715146821111312795802451441327030008960744131194418878593278615168754280426023895980690821436628170322927255827306196773565433938715473341466362749687940980862215030059373801018174430936993307769715679348005361818398848 (-2016029156804868267/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_24 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2470848376981037688381093846091001657994119577022081208582609540099079172244326395527297388895464271985073548704255338313489087094120999832612457072331104111375455689925507538408102016533422127367088865231968926091258154438930221955410151509602434 (-127388299598541919419/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_25 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2597703470573801100600383644431638547994075779957997265956120741461555810107496365948273792745912191382609639224605517496671018445254681231345427707907017343139424031157088303524844714003235376862548115322220833119783215012148110521617401711931522 (-1952140982631140951241/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_26 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2555713446921005593836584991677896559834731784115528188634328979958677354050037120285790273508487706874106203651651916672635201063783862970416058125283767752185227314362884043771955327840357310172641824880090405214202103076411244725870058912579840 (-1020720896763091899/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_27 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2481909466860204273608151530901811600629365961699994434848696762842605482051795030038317535674024181156700198020531981680159012876263016681165384335041829146662271264119636212559735969310041430242475856507885569150032096865842478871611230102675586 (-509690305701944679333/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_28 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2256919069010374797914750590749813876712884998208652271472868746464606153015890504002992264648968366991476790091563826645795740650780358823551773843885703359202433381949182233511395564940106584688248193321771535951226138421251912153666549765603584 (-398601920705671479/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_29 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2643046802219188503785440486012876226059559106545255547402721385155345288208754171266885314097029658808232624824059204250580468124338827089377741282131215667161417675110124381692133877582001779543948015488421965849315425090909893371604037389123714 (-2035758979424676783/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_30 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2911910390813543438784218610717074807977058623331232445071313144330186329468987007032232526382705746989179715771451377463290594569854362846225555075091886086698459366403226901163857904196567980900853792755077522011464114574095413864201593347707010 (-504466386610510162857/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_31 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 1226041615322531181106115046667865246287872234545867944692391204861367903635341343932784953867433760763198661788549625146288796252535679543433370111155340816210339416632507493325742882298614448275122084313427261452064077050053600378664610911854860 (-40675019482172099127/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_32 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 1279393414630326255307217869033328880647428621901559913927313078111781982989502388935501499473593013029541235580030697491140675350118633422700043575371510293677114285415958844559891129836465995517998320982593221312130594725408733391801923262025996 (-250125525384803577/62500000000000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_33 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2553236331653052970552027938789306306099798330968749878025702596072288160285842093264854624294084263467053539575355470341924182329921664368501525779453182174153791333603171247484204695881887961672021024037895059140957703400671329640121426817659010 (-123149699290452471/30517578125000000:ℚ) true)
private def leaf_adv320B1Span2p54_1_34 : ReplayLeaf 199 26 := (decodeReplayLeaf 16 2553236331653052970552033722369893740529232082743658713103566739645099632316612644872009031091048843201581346805145668572957978728750204854128316068235141049436797693678606223160597961919030112536580512260033442849396138203744147307691754459582592 (-504421162998434413143/125000000000000000000:ℚ) true)

private def tree_adv320B1Span2p54_1 : ChartTree 199 26 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.split 1 true
                        (.split 2 false
                          (.leaf leaf_adv320B1Span2p54_1_0)
                          (.leaf leaf_adv320B1Span2p54_1_1))
                        (.leaf leaf_adv320B1Span2p54_1_2))
                      (.leaf leaf_adv320B1Span2p54_1_3))
                    (.leaf leaf_adv320B1Span2p54_1_4))
                  (.leaf leaf_adv320B1Span2p54_1_5))
                (.leaf leaf_adv320B1Span2p54_1_6))
              (.leaf leaf_adv320B1Span2p54_1_7))
            (.leaf leaf_adv320B1Span2p54_1_8))
          (.leaf leaf_adv320B1Span2p54_1_9))
        (.leaf leaf_adv320B1Span2p54_1_10))
      (.split 2 true
        (.leaf leaf_adv320B1Span2p54_1_11)
        (.split 1 true
          (.leaf leaf_adv320B1Span2p54_1_12)
          (.leaf leaf_adv320B1Span2p54_1_13))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B1Span2p54_1_14)
          (.leaf leaf_adv320B1Span2p54_1_15))
        (.split 2 true
          (.leaf leaf_adv320B1Span2p54_1_16)
          (.leaf leaf_adv320B1Span2p54_1_17)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B1Span2p54_1_18)
          (.leaf leaf_adv320B1Span2p54_1_19))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv320B1Span2p54_1_20)
                (.split 1 true
                  (.leaf leaf_adv320B1Span2p54_1_21)
                  (.leaf leaf_adv320B1Span2p54_1_22)))
              (.split 2 false
                (.leaf leaf_adv320B1Span2p54_1_23)
                (.leaf leaf_adv320B1Span2p54_1_24)))
            (.leaf leaf_adv320B1Span2p54_1_25))
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv320B1Span2p54_1_26)
                (.split 1 true
                  (.leaf leaf_adv320B1Span2p54_1_27)
                  (.leaf leaf_adv320B1Span2p54_1_28)))
              (.split 2 false
                (.leaf leaf_adv320B1Span2p54_1_29)
                (.split 1 false
                  (.leaf leaf_adv320B1Span2p54_1_30)
                  (.split 1 true
                    (.leaf leaf_adv320B1Span2p54_1_31)
                    (.leaf leaf_adv320B1Span2p54_1_32)))))
            (.split 0 false
              (.leaf leaf_adv320B1Span2p54_1_33)
              (.leaf leaf_adv320B1Span2p54_1_34))))))

private def supportIndex_adv320B1Span2p54_1 {n : ℕ} (start : ℕ) (h : start+n≤199)
    (j : Fin n) : Fin 199 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span2p54_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span2p54_1.support (supportIndex_adv320B1Span2p54_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p54_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span2p54_1.support (supportIndex_adv320B1Span2p54_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p54_1_through192 : ∀ j : Fin 64, ((model_adv320B1Span2p54_1.support (supportIndex_adv320B1Span2p54_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p54_1_through199 : ∀ j : Fin 7, ((model_adv320B1Span2p54_1.support (supportIndex_adv320B1Span2p54_1 192 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p54_1 : ∀ j, ((model_adv320B1Span2p54_1.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span2p54_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span2p54_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span2p54_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span2p54_1_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span2p54_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span2p54_1_through192 a
    rwa [hEq] at hValid
  by_cases ht199 : j.val<199
  · let a : Fin 7 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_adv320B1Span2p54_1 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_adv320B1Span2p54_1_through199 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span2p54_1_0_valid : leaf_adv320B1Span2p54_1_0.Valid model_adv320B1Span2p54_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B1Span2p54_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_1_valid : leaf_adv320B1Span2p54_1_1.Valid model_adv320B1Span2p54_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span2p54_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_2_valid : leaf_adv320B1Span2p54_1_2.Valid model_adv320B1Span2p54_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p54_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_3_valid : leaf_adv320B1Span2p54_1_3.Valid model_adv320B1Span2p54_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span2p54_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_4_valid : leaf_adv320B1Span2p54_1_4.Valid model_adv320B1Span2p54_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span2p54_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_5_valid : leaf_adv320B1Span2p54_1_5.Valid model_adv320B1Span2p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span2p54_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_6_valid : leaf_adv320B1Span2p54_1_6.Valid model_adv320B1Span2p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span2p54_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_7_valid : leaf_adv320B1Span2p54_1_7.Valid model_adv320B1Span2p54_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p54_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_8_valid : leaf_adv320B1Span2p54_1_8.Valid model_adv320B1Span2p54_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p54_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_9_valid : leaf_adv320B1Span2p54_1_9.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p54_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_10_valid : leaf_adv320B1Span2p54_1_10.Valid model_adv320B1Span2p54_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p54_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_11_valid : leaf_adv320B1Span2p54_1_11.Valid model_adv320B1Span2p54_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span2p54_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_12_valid : leaf_adv320B1Span2p54_1_12.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span2p54_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_13_valid : leaf_adv320B1Span2p54_1_13.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span2p54_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_14_valid : leaf_adv320B1Span2p54_1_14.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv320B1Span2p54_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_15_valid : leaf_adv320B1Span2p54_1_15.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p54_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_16_valid : leaf_adv320B1Span2p54_1_16.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span2p54_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_17_valid : leaf_adv320B1Span2p54_1_17.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span2p54_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_18_valid : leaf_adv320B1Span2p54_1_18.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span2p54_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_19_valid : leaf_adv320B1Span2p54_1_19.Valid model_adv320B1Span2p54_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p54_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_20_valid : leaf_adv320B1Span2p54_1_20.Valid model_adv320B1Span2p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B1Span2p54_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_21_valid : leaf_adv320B1Span2p54_1_21.Valid model_adv320B1Span2p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span2p54_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_22_valid : leaf_adv320B1Span2p54_1_22.Valid model_adv320B1Span2p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span2p54_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_23_valid : leaf_adv320B1Span2p54_1_23.Valid model_adv320B1Span2p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span2p54_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_24_valid : leaf_adv320B1Span2p54_1_24.Valid model_adv320B1Span2p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span2p54_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_25_valid : leaf_adv320B1Span2p54_1_25.Valid model_adv320B1Span2p54_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p54_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_26_valid : leaf_adv320B1Span2p54_1_26.Valid model_adv320B1Span2p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B1Span2p54_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_27_valid : leaf_adv320B1Span2p54_1_27.Valid model_adv320B1Span2p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span2p54_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_28_valid : leaf_adv320B1Span2p54_1_28.Valid model_adv320B1Span2p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span2p54_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_29_valid : leaf_adv320B1Span2p54_1_29.Valid model_adv320B1Span2p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span2p54_1_29 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_30_valid : leaf_adv320B1Span2p54_1_30.Valid model_adv320B1Span2p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span2p54_1_30 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_31_valid : leaf_adv320B1Span2p54_1_31.Valid model_adv320B1Span2p54_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span2p54_1_31 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_32_valid : leaf_adv320B1Span2p54_1_32.Valid model_adv320B1Span2p54_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span2p54_1_32 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_33_valid : leaf_adv320B1Span2p54_1_33.Valid model_adv320B1Span2p54_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span2p54_1_33 (by decide +kernel)
private theorem leaf_adv320B1Span2p54_1_34_valid : leaf_adv320B1Span2p54_1_34.Valid model_adv320B1Span2p54_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p54_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span2p54_1_34 (by decide +kernel)

private theorem valid_adv320B1Span2p54_1 : tree_adv320B1Span2p54_1.Valid model_adv320B1Span2p54_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p54_1_0_valid,leaf_adv320B1Span2p54_1_1_valid⟩,leaf_adv320B1Span2p54_1_2_valid⟩,leaf_adv320B1Span2p54_1_3_valid⟩,leaf_adv320B1Span2p54_1_4_valid⟩,leaf_adv320B1Span2p54_1_5_valid⟩,leaf_adv320B1Span2p54_1_6_valid⟩,leaf_adv320B1Span2p54_1_7_valid⟩,leaf_adv320B1Span2p54_1_8_valid⟩,leaf_adv320B1Span2p54_1_9_valid⟩,leaf_adv320B1Span2p54_1_10_valid⟩,⟨leaf_adv320B1Span2p54_1_11_valid,⟨leaf_adv320B1Span2p54_1_12_valid,leaf_adv320B1Span2p54_1_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span2p54_1_14_valid,leaf_adv320B1Span2p54_1_15_valid⟩,⟨leaf_adv320B1Span2p54_1_16_valid,leaf_adv320B1Span2p54_1_17_valid⟩⟩,⟨⟨leaf_adv320B1Span2p54_1_18_valid,leaf_adv320B1Span2p54_1_19_valid⟩,⟨⟨⟨⟨leaf_adv320B1Span2p54_1_20_valid,⟨leaf_adv320B1Span2p54_1_21_valid,leaf_adv320B1Span2p54_1_22_valid⟩⟩,⟨leaf_adv320B1Span2p54_1_23_valid,leaf_adv320B1Span2p54_1_24_valid⟩⟩,leaf_adv320B1Span2p54_1_25_valid⟩,⟨⟨⟨leaf_adv320B1Span2p54_1_26_valid,⟨leaf_adv320B1Span2p54_1_27_valid,leaf_adv320B1Span2p54_1_28_valid⟩⟩,⟨leaf_adv320B1Span2p54_1_29_valid,⟨leaf_adv320B1Span2p54_1_30_valid,⟨leaf_adv320B1Span2p54_1_31_valid,leaf_adv320B1Span2p54_1_32_valid⟩⟩⟩⟩,⟨leaf_adv320B1Span2p54_1_33_valid,leaf_adv320B1Span2p54_1_34_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span2p54_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p54_1.orders model_adv320B1Span2p54_1.signs := by
    simpa only [model_adv320B1Span2p54_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p54_1.orders model_adv320B1Span2p54_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p54_1.orders model_adv320B1Span2p54_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p54_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p54_0_0_valid
    · exact cap_adv320B1Span2p54_1_1_valid
    · exact cap_adv320B1Span2p54_1_2_valid
    · exact cap_adv320B1Span2p54_1_3_valid
    · exact cap_adv320B1Span2p54_1_4_valid
    · exact cap_adv320B1Span2p54_0_1_valid
    · exact cap_adv320B1Span2p54_0_3_valid
    · exact cap_adv320B1Span2p54_1_7_valid
    · exact cap_adv320B1Span2p54_0_4_valid
    · exact cap_adv320B1Span2p54_0_2_valid
    · exact cap_adv320B1Span2p54_0_6_valid
    · exact cap_adv320B1Span2p54_0_5_valid
    · exact cap_adv320B1Span2p54_0_7_valid
    · exact cap_adv320B1Span2p54_0_8_valid
    · exact cap_adv320B1Span2p54_1_14_valid
    · exact cap_adv320B1Span2p54_1_15_valid
    · exact cap_adv320B1Span2p54_0_9_valid
    · exact cap_adv320B1Span2p54_1_17_valid
    · exact cap_adv320B1Span2p54_1_18_valid
    · exact cap_adv320B1Span2p54_1_19_valid
    · exact cap_adv320B1Span2p54_1_20_valid
    · exact cap_adv320B1Span2p54_1_21_valid
    · exact cap_adv320B1Span2p54_1_22_valid
    · exact cap_adv320B1Span2p54_1_23_valid
    · exact cap_adv320B1Span2p54_1_24_valid
    · exact cap_adv320B1Span2p54_1_25_valid
  have hExtra : model_adv320B1Span2p54_1.extra.eval (chartPoint p X)≤model_adv320B1Span2p54_1.extra.bound := by
    simp only [model_adv320B1Span2p54_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p54_1.signs i (model_adv320B1Span2p54_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p54_1 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p54_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p54_1 valid_adv320B1Span2p54_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p54_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span2p54_1 p ha hb X h

#print axioms solution
