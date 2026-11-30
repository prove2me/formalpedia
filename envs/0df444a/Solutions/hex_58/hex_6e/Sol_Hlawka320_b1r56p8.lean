-- Prove2me | solution 1 for Hlawka320.b1r56p8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:34:53.250922+00:00
-- url     : https://prove2.me/submissions/b2c5e49e-63fb-4a63-8070-944526700b98

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative131d40n64 : Array (ℕ × ℕ) := #[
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

def supportGridRelative131d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative131d40n64[i.val]!⟩

theorem supportGridValidRelative131d40n64 : supportGridRelative131d40n64.Valid (131/91:ℚ) (131/91:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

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
private def cap_relativeHlawka320Band1BoxCap560080_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_0_valid : cap_relativeHlawka320Band1BoxCap560080_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_1_valid : cap_relativeHlawka320Band1BoxCap560080_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_2_valid : cap_relativeHlawka320Band1BoxCap560080_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_3_valid : cap_relativeHlawka320Band1BoxCap560080_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_4_valid : cap_relativeHlawka320Band1BoxCap560080_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_5_valid : cap_relativeHlawka320Band1BoxCap560080_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_6_valid : cap_relativeHlawka320Band1BoxCap560080_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_6) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_7_valid : cap_relativeHlawka320Band1BoxCap560080_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560080_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560080_8_valid : cap_relativeHlawka320Band1BoxCap560080_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560080_8) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560080 : ChartReplay 64 80 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n64 (by decide) (131/91:ℚ) 3257149564513392850775371444647511918356085015219645398695466419423419592301984932203714803064977609982667768452768219942421365420997835233492918061909106356313071161787449946836562653553361945633000847759368360372420024298800015044520470203544507217634984288794552252629971167008738580006171833736148352896930246272699444585535381721160054323161123847915405226692774202172544012232752332516756828678942005175261375718806558621303614861854204489717029854191372655645736008972927935324506238214095544957916586180269676650119948898884342842239505433296562358077347916628963819638468271523930509591821730977688166346872199974684497028358500168831953029963196494075624020899484924684213534660660210999748834305560519308545997664644721199712131558194381866588683925561337385123974366963270132301220389618873092010948610697309677458959058788199585726307595459700090768791188367296490803099568756061397677570238330220197192569493174464032731094995998344509019330445383755672961324796245745746471751492474083047286524456407534388839088415195486333472285386398079692049953789652754601485823814455817281808435848745464091801929307798773579381039412166605650719828614512487728233422973490213806290560024812507387537475443517009318833402943627186148821535931507105902326782499376768133606130024628687393304891169080630336600675035015789587096513210154791058180586476342236789039763122625463945252271303487621732668649449642500587923291729169231147998006885282755667324952077169875676916218706537639395842944174212399776322982224452725414286966449888799968761942735608373808451991532263727726409766563539209875892467351333456651376015222944191794057447843762027668978280144319157607721628567476651605745142604750520418207641079709424741027665764417438833193134119958981192047189117737227715386158199822820978851933839365208699060753460314136626379199989468614322216235443863180288132898673977182233038368063085263705370919011761603155941612054590747949529963801570355694810608299405775746314480422402267783059910439965679677820258315263018802642650702247699087446466813075384622436251 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560080_0,cap_relativeHlawka320Band1BoxCap560080_1,cap_relativeHlawka320Band1BoxCap560080_2,cap_relativeHlawka320Band1BoxCap560080_3,cap_relativeHlawka320Band1BoxCap560080_4,cap_relativeHlawka320Band1BoxCap560080_5,cap_relativeHlawka320Band1BoxCap560080_6,cap_relativeHlawka320Band1BoxCap560080_7,cap_relativeHlawka320Band1BoxCap560080_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560080_0 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3541344828205228719244719221910469389620406809738216548263662293762692057083502938098287890709077425501800333890018624608431170934020454362209613124141853771575585795646925679497706149448567650334088580659979885327582684388834318295106309710905600 (-20394023746150977/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_1 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3537339591567166418773351880574076752851312125969706153257311787487225659184940475144163228038179613640016047582816054178466327825534233825028786769073748534808920976011758138232786582434713429035138165655307224540764527905511900007859042874786049 (-2037095826840201621/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_2 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3546402829715744769021129284055588779904109683542082608086823432437230411267349557242582330624967068796004697544985608336314670653995963769694065379377910478359088052404536744518897470689849909703601366638393397026106764507317850732240888744083713 (-510578792218518063/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_3 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3547186842350235822834379385738352193573711514773670908339712051446947659566164678353985633997465413440517761514692321146118711008092573686583972086493929672596568030024256008782747350141096097416241186894823390655256050519946397531226674286022786 (-255345831958761531/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_4 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3547189707512687865803506335250571985430403524905478455542932124121666260652448828060268721221592479725844346194128404716532427601643203217926037759694786151429316893381987872214652477495225783251895143122234891683773507793300414774939774955520261 (-2042768331286154421/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_5 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3547085389552517248928449709097097077887429545749061290534042375559151772588109048095462421191352099034252886390615618810118995718307959099877449159637766558790354616425232468588074221608407861049879945201841368485813343676809058629659492576624902 (-2042708259093792879/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_6 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3546224356141940003342838722924749239560951485692329837225418662100816440619423895106509897326306076425249759243020406016386729488807168854853216432954324039211245506950248731337351187055857163687013991003320108585056084201928308565461910937633025 (-2042212390242703827/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_7 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3545118351341748410053258311519133722739167810914691434153701617467842057723334623067893897206991561875734342023889863102717994825186029454010931672158613898519384619305565036003802422419716203924753988437303083064848180828818353317594936971067649 (-2041575483519439521/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_8 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3546225241737606750859695175077727749635175994921142151909765657241740633301992735563795127352350920073701909993678721536660264019520267203177529545864366405946799106206380899818004293983589484564408540208633007577501041754625375005691773584638215 (-204221292569320443/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_9 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3546118918163720057625307973043783600109203031616118888607336359570728082423482740404897833282021373076595878261247036355692129984273597952053794071658964398290084670361594744080427385498805004663590810162530922556563760669763252657961536692912392 (-1021075862447832051/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_10 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3545141559157607276204941362388576767297923233188670316349058090579503838202159602240410421908429382694081813650026049997701638214542651819945522615894342145455231914747111817653339190828793749519076054905972711669733104375861122206350595285782658 (-2041588835441068521/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_11 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3544385599068210430067405019042774624237913438010073569222897335873838402408951128938679043180922837242158543759664975481542421851047592204837430217262267443043175415400578761814253705889341092412405569571870876566120796332356056540612636002099330 (-20411534809037367/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_12 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3545964564048371417248323833254272874913400895810961868565179472412805928617988689755480245897175069069194442141274673880658071422402234973897772080923390918077110071774017939399588582784720258332092261721233354543381015775742316018794292906786946 (-2042062786154706021/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560080_13 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3546096075004900794415849343800291847963345169943143822628069101912767095466685804162155204215361318724478865302779565794289003788786349904241091428799353363772243965070403898967048822720764136260295880615573210584327401328172288145202456039751939 (-510534632624601963/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560080 : ChartTree 80 9 :=
  .split 2 true
    (.split 1 true
      (.leaf leaf_relativeHlawka320Band1BoxCap560080_0)
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560080_1)
          (.leaf leaf_relativeHlawka320Band1BoxCap560080_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560080_3)))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560080_4)
        (.leaf leaf_relativeHlawka320Band1BoxCap560080_5))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560080_6)
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560080_7)
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560080_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560080_9))))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560080_10)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560080_11)
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560080_12)
              (.leaf leaf_relativeHlawka320Band1BoxCap560080_13))))))

private def supportIndex_relativeHlawka320Band1BoxCap560080 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560080_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560080.support (supportIndex_relativeHlawka320Band1BoxCap560080 0 (by decide) j)).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560080_through80 : ∀ j : Fin 16, ((model_relativeHlawka320Band1BoxCap560080.support (supportIndex_relativeHlawka320Band1BoxCap560080 64 (by decide) j)).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560080 : ∀ j, ((model_relativeHlawka320Band1BoxCap560080.support j).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560080 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560080_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560080 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560080_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560080_0_valid : leaf_relativeHlawka320Band1BoxCap560080_0.Valid model_relativeHlawka320Band1BoxCap560080 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560080_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_1_valid : leaf_relativeHlawka320Band1BoxCap560080_1.Valid model_relativeHlawka320Band1BoxCap560080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560080_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_2_valid : leaf_relativeHlawka320Band1BoxCap560080_2.Valid model_relativeHlawka320Band1BoxCap560080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560080_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_3_valid : leaf_relativeHlawka320Band1BoxCap560080_3.Valid model_relativeHlawka320Band1BoxCap560080 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560080_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_4_valid : leaf_relativeHlawka320Band1BoxCap560080_4.Valid model_relativeHlawka320Band1BoxCap560080 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560080_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_5_valid : leaf_relativeHlawka320Band1BoxCap560080_5.Valid model_relativeHlawka320Band1BoxCap560080 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560080_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_6_valid : leaf_relativeHlawka320Band1BoxCap560080_6.Valid model_relativeHlawka320Band1BoxCap560080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560080_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_7_valid : leaf_relativeHlawka320Band1BoxCap560080_7.Valid model_relativeHlawka320Band1BoxCap560080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560080_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_8_valid : leaf_relativeHlawka320Band1BoxCap560080_8.Valid model_relativeHlawka320Band1BoxCap560080 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560080_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_9_valid : leaf_relativeHlawka320Band1BoxCap560080_9.Valid model_relativeHlawka320Band1BoxCap560080 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560080_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_10_valid : leaf_relativeHlawka320Band1BoxCap560080_10.Valid model_relativeHlawka320Band1BoxCap560080 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560080_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_11_valid : leaf_relativeHlawka320Band1BoxCap560080_11.Valid model_relativeHlawka320Band1BoxCap560080 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560080_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_12_valid : leaf_relativeHlawka320Band1BoxCap560080_12.Valid model_relativeHlawka320Band1BoxCap560080 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560080_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560080_13_valid : leaf_relativeHlawka320Band1BoxCap560080_13.Valid model_relativeHlawka320Band1BoxCap560080 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560080_13 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560080 : tree_relativeHlawka320Band1BoxCap560080.Valid model_relativeHlawka320Band1BoxCap560080 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band1BoxCap560080_0_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560080_1_valid,leaf_relativeHlawka320Band1BoxCap560080_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560080_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560080_4_valid,leaf_relativeHlawka320Band1BoxCap560080_5_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560080_6_valid,⟨leaf_relativeHlawka320Band1BoxCap560080_7_valid,⟨leaf_relativeHlawka320Band1BoxCap560080_8_valid,leaf_relativeHlawka320Band1BoxCap560080_9_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560080_10_valid,⟨leaf_relativeHlawka320Band1BoxCap560080_11_valid,⟨leaf_relativeHlawka320Band1BoxCap560080_12_valid,leaf_relativeHlawka320Band1BoxCap560080_13_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560080 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560080.orders model_relativeHlawka320Band1BoxCap560080.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560080,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560080.orders model_relativeHlawka320Band1BoxCap560080.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560080.orders model_relativeHlawka320Band1BoxCap560080.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560080.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560080_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560080.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560080.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560080,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560080.signs i (model_relativeHlawka320Band1BoxCap560080.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560080 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n64,support_relativeHlawka320Band1BoxCap560080,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560080 valid_relativeHlawka320Band1BoxCap560080
private def cap_relativeHlawka320Band1BoxCap560081_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9968153366421/10000000000000:ℚ),(1559503/100000000:ℚ),(1559503/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_6_valid : cap_relativeHlawka320Band1BoxCap560081_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_6) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(4337646283/1000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(4337646283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560081_7 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(30047/50000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_7_valid : cap_relativeHlawka320Band1BoxCap560081_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560081_8 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999717926783/1000000000000:ℚ),(511411/100000000:ℚ),(8929/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_8_valid : cap_relativeHlawka320Band1BoxCap560081_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_8) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560081_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9935866647671/10000000000000:ℚ),(1556097/100000000:ℚ),(820933/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_9_valid : cap_relativeHlawka320Band1BoxCap560081_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_9) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(4337646283/1000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(4337646283/1000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560081_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9925113547671/10000000000000:ℚ),(820933/25000000:ℚ),(483269/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_10_valid : cap_relativeHlawka320Band1BoxCap560081_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_10) (p:=(13/4:ℚ)) (caps:=![⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560081_12 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156000976221/156250000000:ℚ),(780377/50000000:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_12_valid : cap_relativeHlawka320Band1BoxCap560081_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_12) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560081_13 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9951707531957/10000000000000:ℚ),(3286351/100000000:ℚ),(142449/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560081_13_valid : cap_relativeHlawka320Band1BoxCap560081_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560081_13) (p:=(13/4:ℚ)) (caps:=![⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560081 : ChartReplay 64 117 14 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n64 (by decide) (131/91:ℚ) 54780245619618975194752914413577639009997800761951368610409753176574305577898977094667496386769052311585843663285585052489461616517805389888850943945777744727424011172398772084521536186225500285479518763320770141487767082610481796740291511600993711448239699491498923793558014432868176827089669034330132004252098002972618004541364854533594767941874134251585599973612571000031700455697503071807307720268401411630205067032162225030046107286647544699185606179548664084657557091602914171383029592458799698865083029275382810979792863850771894167014945460326624342651200481974536606119036453268339546034125576488455178666138899270767355057661773226128632533181482781622103927211757061194602793764695615449699488928254079936441305926145037111172565116441681219086380623692178700770780986862422657859613611018305295229067972483318761285113949840372560417380118124021347096193518511143858307615524526837181157305474649955905561842524285612540367610719673762091128090046283257165452184190508186381026483139428625421651155335568767839444966210781760019989015129404477271526988826618398026736472363966977838454563526372112090105468764890262315099031455872971155178689416015005029404581388231126290015870428812717763691042224327742814500089754079751710470182519293959383911775171274308901034162333112254409187924246360856599409883661179527481980721893884397181665155282248880043527239163177512976991760989908564808031020162798844150894150561693520787070859088166073800684277633231193086695664447372889600758429751796243367162235662141327997398378419563925075582364736784894394349975869192044081560713321258013315783881817492397528329523338975837079195006166500857770407336145673038460707225977605175283961020290243252772283716593947759204783875043610573362053523293340349865762669368701082850215231692464746230068548781221276953688919018137744207951083962508209284192352043222621885379675528061050687315271415249412744539186520474953110897230071188885442281142789722927438469359143805358237198340118457464615113877236850224270529856743606536156963577835856377471099651619080102063722411251562367817535588431028744706455261935466771614404744370516252268601386147556110556667502639325569075777492420241903173604258530135382518153827661129876888364801183141578755744088135035202281125822830393654182144583346751578234650327168144520794712431455351411697806933058971868146063774785119506767675297705813332252173279812395435187556704309390691401048752378343014068589250505080961868388267726135896492396135292348801750481443920773289948852331166345266161678663727208909497845968334100946416749080062219502448422742824157849161643823190669545038560434151424020443766801954088924454530820586117546826587798765305834783285814176938451212043767250541854879230638481384037298377597828585467236032783013996499401362548554310090447171423439131214596770724355152820319098731041964015744755011021276292953826603034360944095508408270417207403485532364017159558491213229023429065190423195016478062780226226564355356673054548160960231073707476435484177384795022 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560080_7,cap_relativeHlawka320Band1BoxCap560080_2,cap_relativeHlawka320Band1BoxCap560080_8,cap_relativeHlawka320Band1BoxCap560080_1,cap_relativeHlawka320Band1BoxCap560080_6,cap_relativeHlawka320Band1BoxCap560080_4,cap_relativeHlawka320Band1BoxCap560081_6,cap_relativeHlawka320Band1BoxCap560081_7,cap_relativeHlawka320Band1BoxCap560081_8,cap_relativeHlawka320Band1BoxCap560081_9,cap_relativeHlawka320Band1BoxCap560081_10,cap_relativeHlawka320Band1BoxCap560080_3,cap_relativeHlawka320Band1BoxCap560081_12,cap_relativeHlawka320Band1BoxCap560081_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560081_0 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547395139660469585945163837991967626252535741732187187674093474458360716031899959876764736604916465153382026574107875465541233795487689240903996842843268200136948809831360474990859545543878694158926647715444616003001268915236989735024521380675715 (-1021443340814112777/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_1 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3534303118447863067088553604527637919440164214883846263709245168952261612808664060244378261033631974442442150419822506511598913354065897470494902336658806710010866907793593576178537097442336642275331744068945267662888704410351129348849232261828739 (-2035347171830181297/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_2 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547394670815704774065205158388023479416411461827036697512668009542397500661096810204336136204967587671274235362529521826078165830987738748996166608180166246586076340492216185947337893313077946672557519729660496648831884583079225802686232772829312 (-408577271336667633/100000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_3 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3534302649603098255212712834301947085565943434295221971255680159054680641569145418796418552279918608562926539937160252107297087060406753445863085547995993090570910810672525232938237029792335822310265034559762762231345748832371830010212489907515520 (-2035346885576128671/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_4 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547148761736561032742418882413085207453499695943536256847714886519896871242001830371239630112781198360427198160056536392792063498307126675172066759613474218264021416264561549906329719690557511697279301725540413388968747141110265104045339138187393 (-2042744784068426157/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_5 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3533229281607923692288426326484850393726757750575348266636435538809329861202303233928838751306767546927483455877483331306471532643371751406310328720957413673493621496796696938920942685894063217965981288484388311018595610664675241207994735980003459 (-2034728747265325371/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_6 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547148318938727599314497673427940830797701542825990427484397506656990678693413315833432948544472021198981991670645005735346606813166973121408422252231104246699356348785113755155753073463439043146389838208321672863903224581978168533908677688402048 (-1021372246484417091/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_7 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3533228786716227501990154234667436615946627066579784990924409202337978199395798588033341126442396744885848019311714631526690672261442766861718108789785767083500499110733193401604824315243166586579139110778651206897499037434780516755750800378441856 (-508682116474983477/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_8 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3540284014830979107247308372835180458111793295246747236627069332890425341889857136557686802518087140892848751278477666001998602941347884964337927212245397174754872753837103233994927847221242389094753692783146191590445686569345829402454294672273539 (-2038791488744161821/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_9 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3546866803704389452904354936992299458459565455135915437183667610022824854005543332087769630585343669175041597476928005494480769420280265758945608824209909279871126654137762153361829954975416089058961835294095545837079417510208425044144108125208705 (-40851647662103733/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_10 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3534992242111341748067656359881469029021135891807759567264584452979328556136246543855479496817420576954492535829357723133549044731142290454472812464741536584527622860221097227220685611491297737364351691178963229622290421209474780495281222577938563 (-508936007458451187/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_11 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3546866334859624641039497186302129074273100898891921985726744328763104912908146436660665899003343273546813018089384738189125064970573321866309557372698083433778204213000848382744038910348362757482861466718491496588081389332132672828377659068862592 (-2042582145817311771/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_12 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3534991747219645557770697140857402865250758915605555644253377351781353168740235647498979998653982460135110715635890798709641700222189763112878580799111148358882806630456914595721613292363196487867215951132190401236324084549728873973595933244190848 (-63616991690065161/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_13 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3539414880824743452684491555802159160693438064575897766560419839752038143193945255643060721715024249884985130653533233584389980753003832552773805057613518395264914671721915531129543157924515484348767754540801354603329322082348226654023058226942083 (-163063277419053/40000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_14 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547397614118950367946468539087094177036046314993248814033735171988223160326209357451063427508732209798061502058128098134913893776714593794847265540612998467351138927493252202275975128375366970414366371977563530222951856650067034097337408702673025 (-40857761651789703/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_15 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3534384879765460045372903139539479705619851233517049509609317540589922520941813053014928108189950904569288440829552884123473583979225250325887261300403207916002208145752348547872469433486003593912363488833176185740047629602389419475068626796384385 (-40707885010061577/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_16 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547150272458580624861154609854151390303702762287805826673604247056660365319594678886917673223436177000976691420149622503039239854386995538026791548331189734443881294820416131843890421720521148050745373303300864777202124907297452700424810244825217 (-2042745629721147879/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_17 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3533228786716227501990154234667436615946627066579784990924409202337978199395798588033341126442396744885848019311714631526690672261442766861714754856852715591597838355730690782855456833287147777089337761103835873997778137918831784013338090142994561 (-508682118796350027/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_18 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3546798769119628843686620029947895849635793303232058045914674650315502937502290095835658957351580827355755920828863869198264949093542806557070326153098698262234547216783419210170684144831188773750518880985304220866760871650140912476115612096233734 (-2042543224192685763/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_19 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547453562927551385787759150798690809056295895816337923597174141700700500982509143438803536981940415508702517294729196297214933157929625223776715425627772953683989205429652347080996266040783973288171082619276765047864480418029886025089546228826374 (-408584067716189451/100000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_20 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547220104281605857961449455617343050510806399357431484833576398815258308865797079180113945506575987887684164603855273662178911473503401590543718230942502243442263642979054922920698565217204921670325483600991219218918543186653054955174638488092934 (-2042785850124907887/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_21 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3543459630657707495672271101604724762744781659859045088247885962844882318360497130257086954599995626029717159774239395964375351801747500890982535237847112726115992553196400018162018329787842902759217886786248459790549204945023558838390850990239874 (-2040620274611369913/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_22 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3544306442443751858916178473135805011823524965963462690626368164568598117745159322755654179005076537327232469864935884172261885687555371132190270191169897758792869934416683809651280248786959714130939584009922860636102472514259938953072328765124736 (-2041107925745430987/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_23 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3539877526419887511163088281105864520133615525143867111373699244963833705672490583552999992128188403005899103626536096008211736726349243952220811713184462949629833709509359575555490570351219018676215587403922690225036030504834886963926695174963467 (-509639346739253421/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_24 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547363701014295544721890726744567468448991269814608366826084807859033672854448106507897568277549774536541011196474871633381875069230777363762661862748676209626752460276713859870558534203499954758522395651383699408221086968875694723366230086091014 (-510717131866984791/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_25 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3547165535960368357698640593286045483746894188983873305719985052542138754043650935742272762665758247965968930038347030949104355853004627802219309887369762486113387184520251819382369132616492809577335892412684593496742861875168417091941711179120902 (-51068860571374641/12500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_26 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3545267339789233613826778415287035899422048968974285869192994108196738922710401595233879124224848860057878576377398825672817933021530982498964163598493177449381928225451160170082743081428841727453367567635194753719863280553045612205949494990041218 (-408332255873620419/100000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_27 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3543693506054554046842510694194175468476806573597459318828922376974297162534241921216294485613291862227784187818270346551157742878828197658646140899001217593729680819464962399059679366521037650229676194008118797031943945069356543725458886460792962 (-2040754917739488021/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_28 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3544535889862264066933001377706760758595954609203643886563112001569966732970412405657744442800253241167210190401220941045257262091819039964830991872108333800231023443695928705458634123921832131292407499497834500215462999890144519975922443068121216 (-127577501469337413/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_29 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3539514640571922802139950490192012244143060846287160944463829032927859242860478250656151096996909249017416884982593817886231019517791919821690895338663875555736558503632561895569051997946705465251623768685155941718805420700207806145220371149979915 (-40766968214976561/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_30 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3545216730601564817225714760675053146091670529454613523243500886256444055758707574588940621443790142717028561335303723468407317582085678419897415536600645195584817715376684179366768822759027782475805365709325906612690209737845394158003749761810693 (-2041632132206503581/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_31 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3546866334859624641039497186302129074273100898891921985726744328763104912908146436660665899003343273546813018089384738189125064970573321866309557372698083432987748387868409696140508824352328520545406660693500655948734423588304634703035517284995201 (-2042582144543644803/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_32 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3535002165992197643940242880102150896548295938083201088263143988539273962112657695549009757347445481322811876814636582604616718345994332592900567444301663423184240677908271598094606980935519893802224337242659319066744125029158316339304557997359233 (-2035749722849188929/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_33 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3546131446737713245893030192722308142744011086176503730365656138443946815764888942693785360526394897108527910705256671812910231990813898393938368815901999901227530906176059304435567815566483974380230691183140273848788966037522794688432107933630731 (-510539726082359763/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_34 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3546290567441503905242672618170988719984353962395047266676169853523605779363852619681227275996589077693612077797649902897339258344727602387647995931680696575052918439796820330777382480459270403210808924730846240433630435567545805070268770252194059 (-204225053636419227/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_35 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3541629755587577452860650634505694275472461661596186297404294661121483264259098768501235290717687225215235720533237679077122310190238563502502569700734357280218697349467897646525020351838261588750476262319871945073731451465164575862865853784752395 (-2039566454191071777/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560081_36 : ReplayLeaf 117 14 := (decodeReplayLeaf 16 3545172685240603850965526370621294985346560741534017393437764753714287964553450344167610379959166692209548657782126575754719315410442761688988312595299261102321738203752535958379702994883190438163160468980632368377376426399344015521566013673144581 (-127600425928241553/31250000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560081 : ChartTree 117 14 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_4)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_7))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560081_8))
      (.split 2 true
        (.split 0 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_9)
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_10))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_12)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560081_13)))
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_14)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_15))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_16)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_17)))
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560081_18)
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560081_19)
                      (.leaf leaf_relativeHlawka320Band1BoxCap560081_20)))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560081_21))
                (.leaf leaf_relativeHlawka320Band1BoxCap560081_22))
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_23))
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.split 1 false
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560081_24)
                      (.leaf leaf_relativeHlawka320Band1BoxCap560081_25))
                    (.leaf leaf_relativeHlawka320Band1BoxCap560081_26))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560081_27))
                (.leaf leaf_relativeHlawka320Band1BoxCap560081_28))
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_29))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560081_30))
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_31)
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_32))
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_33)
              (.leaf leaf_relativeHlawka320Band1BoxCap560081_34))
            (.leaf leaf_relativeHlawka320Band1BoxCap560081_35)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560081_36)))

private def supportIndex_relativeHlawka320Band1BoxCap560081 {n : ℕ} (start : ℕ) (h : start+n≤117)
    (j : Fin n) : Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560081_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560081.support (supportIndex_relativeHlawka320Band1BoxCap560081 0 (by decide) j)).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560081_through117 : ∀ j : Fin 53, ((model_relativeHlawka320Band1BoxCap560081.support (supportIndex_relativeHlawka320Band1BoxCap560081 64 (by decide) j)).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560081 : ∀ j, ((model_relativeHlawka320Band1BoxCap560081.support j).witness).Valid supportGridRelative131d40n64 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560081 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560081_through64 a
    rwa [hEq] at hValid
  by_cases ht117 : j.val<117
  · let a : Fin 53 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560081 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560081_through117 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560081_0_valid : leaf_relativeHlawka320Band1BoxCap560081_0.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_1_valid : leaf_relativeHlawka320Band1BoxCap560081_1.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_2_valid : leaf_relativeHlawka320Band1BoxCap560081_2.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_3_valid : leaf_relativeHlawka320Band1BoxCap560081_3.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_4_valid : leaf_relativeHlawka320Band1BoxCap560081_4.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_5_valid : leaf_relativeHlawka320Band1BoxCap560081_5.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_6_valid : leaf_relativeHlawka320Band1BoxCap560081_6.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_7_valid : leaf_relativeHlawka320Band1BoxCap560081_7.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_8_valid : leaf_relativeHlawka320Band1BoxCap560081_8.Valid model_relativeHlawka320Band1BoxCap560081 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_9_valid : leaf_relativeHlawka320Band1BoxCap560081_9.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560081_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_10_valid : leaf_relativeHlawka320Band1BoxCap560081_10.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_11_valid : leaf_relativeHlawka320Band1BoxCap560081_11.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560081_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_12_valid : leaf_relativeHlawka320Band1BoxCap560081_12.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_13_valid : leaf_relativeHlawka320Band1BoxCap560081_13.Valid model_relativeHlawka320Band1BoxCap560081 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_14_valid : leaf_relativeHlawka320Band1BoxCap560081_14.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_15_valid : leaf_relativeHlawka320Band1BoxCap560081_15.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_16_valid : leaf_relativeHlawka320Band1BoxCap560081_16.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_17_valid : leaf_relativeHlawka320Band1BoxCap560081_17.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_18_valid : leaf_relativeHlawka320Band1BoxCap560081_18.Valid model_relativeHlawka320Band1BoxCap560081 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560081_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_19_valid : leaf_relativeHlawka320Band1BoxCap560081_19.Valid model_relativeHlawka320Band1BoxCap560081 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560081_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_20_valid : leaf_relativeHlawka320Band1BoxCap560081_20.Valid model_relativeHlawka320Band1BoxCap560081 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_21_valid : leaf_relativeHlawka320Band1BoxCap560081_21.Valid model_relativeHlawka320Band1BoxCap560081 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560081_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_22_valid : leaf_relativeHlawka320Band1BoxCap560081_22.Valid model_relativeHlawka320Band1BoxCap560081 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560081_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_23_valid : leaf_relativeHlawka320Band1BoxCap560081_23.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_24_valid : leaf_relativeHlawka320Band1BoxCap560081_24.Valid model_relativeHlawka320Band1BoxCap560081 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560081_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_25_valid : leaf_relativeHlawka320Band1BoxCap560081_25.Valid model_relativeHlawka320Band1BoxCap560081 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_26_valid : leaf_relativeHlawka320Band1BoxCap560081_26.Valid model_relativeHlawka320Band1BoxCap560081 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560081_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_27_valid : leaf_relativeHlawka320Band1BoxCap560081_27.Valid model_relativeHlawka320Band1BoxCap560081 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560081_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_28_valid : leaf_relativeHlawka320Band1BoxCap560081_28.Valid model_relativeHlawka320Band1BoxCap560081 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560081_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_29_valid : leaf_relativeHlawka320Band1BoxCap560081_29.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_29 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_30_valid : leaf_relativeHlawka320Band1BoxCap560081_30.Valid model_relativeHlawka320Band1BoxCap560081 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_30 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_31_valid : leaf_relativeHlawka320Band1BoxCap560081_31.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560081_31 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_32_valid : leaf_relativeHlawka320Band1BoxCap560081_32.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_32 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_33_valid : leaf_relativeHlawka320Band1BoxCap560081_33.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560081_33 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_34_valid : leaf_relativeHlawka320Band1BoxCap560081_34.Valid model_relativeHlawka320Band1BoxCap560081 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560081_34 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_35_valid : leaf_relativeHlawka320Band1BoxCap560081_35.Valid model_relativeHlawka320Band1BoxCap560081 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560081_35 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560081_36_valid : leaf_relativeHlawka320Band1BoxCap560081_36.Valid model_relativeHlawka320Band1BoxCap560081 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560081) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560081_36 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560081 : tree_relativeHlawka320Band1BoxCap560081.Valid model_relativeHlawka320Band1BoxCap560081 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560081_0_valid,leaf_relativeHlawka320Band1BoxCap560081_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560081_2_valid,leaf_relativeHlawka320Band1BoxCap560081_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560081_4_valid,leaf_relativeHlawka320Band1BoxCap560081_5_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560081_6_valid,leaf_relativeHlawka320Band1BoxCap560081_7_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560081_8_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560081_9_valid,leaf_relativeHlawka320Band1BoxCap560081_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560081_11_valid,leaf_relativeHlawka320Band1BoxCap560081_12_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560081_13_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560081_14_valid,leaf_relativeHlawka320Band1BoxCap560081_15_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560081_16_valid,leaf_relativeHlawka320Band1BoxCap560081_17_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560081_18_valid,⟨leaf_relativeHlawka320Band1BoxCap560081_19_valid,leaf_relativeHlawka320Band1BoxCap560081_20_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560081_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_22_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_23_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560081_24_valid,leaf_relativeHlawka320Band1BoxCap560081_25_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_26_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_27_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_28_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_29_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560081_30_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560081_31_valid,leaf_relativeHlawka320Band1BoxCap560081_32_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560081_33_valid,leaf_relativeHlawka320Band1BoxCap560081_34_valid⟩,leaf_relativeHlawka320Band1BoxCap560081_35_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560081_36_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560081 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560081.orders model_relativeHlawka320Band1BoxCap560081.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560081,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560081.orders model_relativeHlawka320Band1BoxCap560081.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560081.orders model_relativeHlawka320Band1BoxCap560081.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560081.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560080_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_10_valid
    · exact cap_relativeHlawka320Band1BoxCap560080_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_12_valid
    · exact cap_relativeHlawka320Band1BoxCap560081_13_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560081.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560081.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560081,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560081.signs i (model_relativeHlawka320Band1BoxCap560081.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560081 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n64,support_relativeHlawka320Band1BoxCap560081,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560081 valid_relativeHlawka320Band1BoxCap560081
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560080 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560081 p ha hb X h he ht

#print axioms solution
