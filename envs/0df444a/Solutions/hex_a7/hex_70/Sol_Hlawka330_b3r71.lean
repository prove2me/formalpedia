-- Prove2me | solution 1 for Hlawka330.b3r71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:41:38.939739+00:00
-- url     : https://prove2.me/submissions/e9cece6a-d243-46ab-96aa-dfb20ebbe16b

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

def gridExponentsRelative279d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109703771975, 10109703771978), (10219749956070, 10219749956073), (10330136974744, 10330136974747),
  (10440863269732, 10440863269735), (10551927301663, 10551927301666), (10663327549690, 10663327549693), (10775062511131, 10775062511134),
  (10887130701116, 10887130701119), (10999530652251, 10999530652254), (11112260914282, 11112260914285), (11225320053773, 11225320053776),
  (11338706653794, 11338706653797), (11452419313609, 11452419313612), (11566456648382, 11566456648385), (11680817288882, 11680817288885),
  (11795499881202, 11795499881205), (11910503086480, 11910503086483), (12025825580632, 12025825580635), (12141466054083, 12141466054086),
  (12257423211518, 12257423211521), (12373695771623, 12373695771626), (12490282466848, 12490282466851), (12607182043164, 12607182043167),
  (12724393259829, 12724393259832), (12841914889166, 12841914889169), (12959745716335, 12959745716338), (13077884539120, 13077884539123),
  (13196330167715, 13196330167718), (13315081424517, 13315081424520), (13434137143927, 13434137143930), (13553496172148, 13553496172151),
  (13673157366994, 13673157366997), (13793119597702, 13793119597705), (13913381744745, 13913381744748), (14033942699656, 14033942699659),
  (14154801364845, 14154801364848), (14275956653433, 14275956653436), (14397407489078, 14397407489081), (14519152805814, 14519152805817),
  (14641191547887, 14641191547890), (14763522669596, 14763522669599), (14886145135141, 14886145135144), (15009057918470, 15009057918473),
  (15132260003131, 15132260003134), (15255750382126, 15255750382129), (15379528057771, 15379528057774), (15503592041553, 15503592041556),
  (15627941353998, 15627941354001), (15752575024534, 15752575024537), (15877492091364, 15877492091367), (16002691601333, 16002691601336),
  (16128172609805, 16128172609808), (16253934180542, 16253934180545), (16379975385578, 16379975385581), (16506295305105, 16506295305108),
  (16632893027358, 16632893027361), (16759767648495, 16759767648498), (16886918272494, 16886918272497), (17014344011037, 17014344011040),
  (17142043983407, 17142043983410), (17270017316378, 17270017316381), (17398263144119, 17398263144122), (17526780608086, 17526780608089),
  (17655568856927, 17655568856930), (17784627046384, 17784627046387), (17913954339194, 17913954339197), (18043549905000, 18043549905003),
  (18173412920256, 18173412920259), (18303542568138, 18303542568141), (18433938038454, 18433938038457), (18564598527557, 18564598527560),
  (18695523238261, 18695523238264), (18826711379755, 18826711379758), (18958162167523, 18958162167526), (19089874823260, 19089874823263),
  (19221848574795, 19221848574798), (19354082656010, 19354082656013), (19486576306766, 19486576306769), (19619328772827, 19619328772830),
  (19752339305784, 19752339305787), (19885607162984, 19885607162987), (20019131607459, 20019131607462), (20152911907851, 20152911907854),
  (20286947338350, 20286947338353), (20421237178620, 20421237178623), (20555780713734, 20555780713737), (20690577234111, 20690577234114),
  (20825626035446, 20825626035449), (20960926418653, 20960926418656), (21096477689794, 21096477689797), (21232279160027, 21232279160030),
  (21368330145539, 21368330145542), (21504629967489, 21504629967492), (21641177951948, 21641177951951), (21777973429844, 21777973429847),
  (21915015736903, 21915015736906), (22052304213594, 22052304213597), (22189838205075, 22189838205078), (22327617061138, 22327617061141),
  (22465640136156, 22465640136159), (22603906789033, 22603906789036), (22742416383147, 22742416383150), (22881168286306, 22881168286309),
  (23020161870694, 23020161870697), (23159396512823, 23159396512826), (23298871593487, 23298871593490), (23438586497708, 23438586497711),
  (23578540614697, 23578540614700), (23718733337804, 23718733337807), (23859164064471, 23859164064474), (23999832196190, 23999832196193),
  (24140737138459, 24140737138462), (24281878300738, 24281878300741), (24423255096403, 24423255096406), (24564866942710, 24564866942713),
  (24706713260749, 24706713260752), (24848793475406, 24848793475409), (24991107015318, 24991107015321), (25133653312841, 25133653312844),
  (25276431804003, 25276431804006), (25419441928469, 25419441928472), (25562683129506, 25562683129509), (25706154853940, 25706154853943),
  (25849856552121, 25849856552124), (25993787677890, 25993787677893), (26137947688537, 26137947688540), (26282336044773, 26282336044776),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative279d80n128[i.val]!⟩

theorem supportGridValidRelative279d80n128 : supportGridRelative279d80n128.Valid (279/199:ℚ) (279/199:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2231/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1099939655681/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1504844374633/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6099939655681/5000000000000 : ℝ) ^ (2231/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6099939655681/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2231/640:ℚ)) ⟨6099939655681, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2740944737199/2000000000000 : ℝ) ^ (2231/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2740944737199/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2231/640:ℚ)) ⟨2740944737199, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2231/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(848243543/669300000:ℚ),(1171772367/557750000:ℚ),(727283/1000000:ℚ),(1099939655681/5000000000000:ℚ),(1504844374633/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0710_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62500000017/62500000000:ℚ),(81567/50000000:ℚ),(81567/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_0_valid : cap_relativeHlawka330Band3Box0710_0.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_0) (p:=(2231/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(3555123997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3555123997/5000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0710_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62500000017/62500000000:ℚ),(3641/12500000:ℚ),(81567/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_1_valid : cap_relativeHlawka330Band3Box0710_1.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_1) (p:=(2231/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(126923779/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126923779/2000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0710_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998324915771/10000000000000:ℚ),(297141/100000000:ℚ),(163127/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_2_valid : cap_relativeHlawka330Band3Box0710_2.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_2) (p:=(2231/640:ℚ)) (caps:=![⟨(126923779/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126923779/2000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(3555123997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3555123997/5000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0710_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(7797883049/7812500000:ℚ),(165991/10000000:ℚ),(40763/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_3_valid : cap_relativeHlawka330Band3Box0710_3.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_3) (p:=(2231/640:ℚ)) (caps:=![⟨(3555123997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3555123997/5000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(3555123997/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0710_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(7797883049/7812500000:ℚ),(455531/50000000:ℚ),(165991/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_4_valid : cap_relativeHlawka330Band3Box0710_4.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_4) (p:=(2231/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19915742739/2500000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(19915742739/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0710_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(455761/50000000:ℚ),(455761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_5_valid : cap_relativeHlawka330Band3Box0710_5.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_5) (p:=(2231/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19915742739/2500000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(19915742739/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0710_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62500000017/62500000000:ℚ),(455761/50000000:ℚ),(81567/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0710_6_valid : cap_relativeHlawka330Band3Box0710_6.Valid (2231/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0710_6) (p:=(2231/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3555123997/5000000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19915742739/2500000000000:ℚ),(3555123997/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0710 : ChartReplay 128 157 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n128 (by decide) (279/199:ℚ) 186813127369830755638724796505559367624121408876205416791666435090831468082298634219651409934530591600414596054436156431026054914590410793813139938249804836895093296909224735814777851009566323719547946903817189963491568541471911246322970037510271179946510363680148417838402858514557149510772090682395750188839374570727966645025345587425217058443116156500494318822891300068810897911666244253519430563578228467961076655171794495271496131594121081638428103689240052760398775316046168975381684111006437112403070157496757492435657820621482593654116433705120140939433846924156306451124156463165868484178464013735682652663797227390978312659391575376824500456685621919960957631797322820440139108779135254066003950931376767047948259594875046442693443034266834530723406863140954162622211232912741120246054746284066400920272390019020594801809533160563169684575498168987811635205556582388735127584681136892957084131030783664993810447916580095073831081887080932716811378066006946119640426316307893606824744513100097035690923309416829471443296908214438587590876383900709445579727981773537033810288086121520160156531053517961017106149019794939884009402116503736946466753767920114832792100776575147832718818999549853798250600665215563687574976205511023657827938281402089847266418723875999977405566411312220310533228069516099785902653983909690177439845651090086938156217195230556624963325481256193734045533031600350623646786924826497684833493231650139667226715818900603022938332803370875152003593879466841706704596271612834010733929274694570394251445356625278418698935360180321207244506046812943554270973610514833066721932032597177379369416355009673307881396090881062923096243929461752080116545843812626787695940187538292299779547181299134907467994136578085135821058866918987588184738065979030048700715480611950268217564955166677943183530720636962746049685531047601467457313664798074852379964058619187435341191817724639625852407255205301789955791437785681133437772604428504472284181179586846453320204028783033507650992324958371641866245850817416713877314055378820622077039920628434372506568437315122139524530774781784632546831218966659284668808918345407180563311747048831850644630163727330962036546572670943788805503446722154751427899628712406265219392854138633998732132703192065768376362936504449263649767264423177980867409072542331428044788427801957794646330337612993410936931731214826083349338368601011300290533289490073134047825399324729342738674950845253299461378305720520948551156400466711229816572983161660574991911277591494870144578094112517967953363065594241039492785099540922033592944759241566547491481230050296536176061506097806518426284001704595369386335205158578322893971039524282046042913676729296627148421287508606552119676018903505060286738668914872902982207385879872145446192980032753719984618265022745732743484688773535135428599156808599943475217161210283307397068035146601813902714531456162882385450855259127864744659221954512420599056431161525733187700944698308482230833780490652144471432409866859128243222942599472588707419093431653586412011457528440015280345989317825696353931573968948282512892094579671032135263537861548574818603699188442402891181870703516028078279884627188262052241961462998060150813994593909568839992740119638646574282639666376001055192543412816860785211787812403802989368832220042037245819889555013096268916459459202092124624057694178107508402179693543498301128315811503217943772119266327327657583809947185643415938795130446887429900208050997384275278400020782966163092621836571995144002634356099481865573504072549046290226812956631524076296161819446858956765633375477284160149825836823990932909190916516253592008919300473144128200748230511340176360140232404090526155686455240277108242011286889114200135799178077596548891489667029668072655495970652402507728955437081077563865836307237801648672144364891965889949185438821704559595595838983412576521657392036009744197182276710175674019854508295349016863974773757872314855452732627026953364056618289405379446080415691152149821526141773304363373876916982178243904521784181156971447539666101240 j.val
  caps := ![cap_relativeHlawka330Band3Box0710_0,cap_relativeHlawka330Band3Box0710_1,cap_relativeHlawka330Band3Box0710_2,cap_relativeHlawka330Band3Box0710_3,cap_relativeHlawka330Band3Box0710_4,cap_relativeHlawka330Band3Box0710_5,cap_relativeHlawka330Band3Box0710_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0710_0 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3995896912455666590904291765300816057609377266318300882330630963971159598256207868011660880821949058964274871737995128647030038565860115283055950048589360633406069088832790811725479354787958603314642499299306174096065629366480592304101310635135232 (-2566956761783678235807/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_1 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996933918934636726521198720505510784696942365504376292440494465820246254121771417129877175870529046055730151830530961988939215740165720470388699214894532378228116800332260955253192951205492865832309925970458576374843162651834947705834192700133632 (-205409835618407692319451/44620000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_2 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3997020472887606761772774564656710218187655807583442448583394470868286566294207690382279578510687226314686915334623244953926104823846831370530404328894551500499216385249141813920835341613931469048278121669060142239647249356337252010258163799277697 (-205414285741122946548891/44620000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_3 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3997419303500873393061352875499145121284806839750368720590531282143005637668772858211278236903271364614975240466611982487460303633368786047883030902108502629911598243261263855949252724989909667709592043058404573890553458902630718153110099146789122 (-102717390540076467964411/22310000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_4 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3997273544872879777103180792541089412804764197384272590451132259099426092749714093542850265035066559981569323162511165167297101347187561447620383466229078683464052809303748102173085824169614931621637668612879142992763457294734870608806923613720832 (-160490074695222341577/34859375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_5 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3997279457526303215215438852273994655364086893337408400837216437273876798897430051892499959448861136895453030918581580535562021384796451445220935855407139844763477265631007135230029847254268790183014583343542049177638807065825943339851270680957184 (-2567844985168861394907/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_6 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3997171753465052693005944746080048776395842261377036243296679094128965555094613855593863742660377746585880474225163727804565410949551826409664697057901681871898049462200016298215330414681265514515159477310103781311082874464406236845450676156977408 (-160485985502447901243/34859375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_7 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996539802815949322842214240120190328624012907247178498598186995503374223417350525128524730232197242684690472173711088472593040627168588456728227505077359857836329763639561259776779028413862132979603832308422222931647464839125323878304474710597760 (-641842446031438483147/139437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_8 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996276989278340769454254268893986863968785660968377977867332727420709405322420410709172480255060829833685327098343434636292424962512181319439404175615417780001261617470038408674706792602460993928485063756567458602489078835687409990199559273390208 (-1283600471340757179591/278875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_9 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996099974332692871926438650203158590607837098817352529743535682785420919205042913346702860134927008178867648324989245014877437057273645239686085765910792833283200934506961542515882011648374744974117379896762983961096522011275197476354601270386816 (-2567087243036797489263/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_10 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996118493700903253584660353194070326442970874210979315371311795460058389763394553066013298792323343977191080089110395862322776103036860421945718226516190984441947879623919965794163811985493156017888062381263943291123087114961267836155481033912448 (-1283549582399022827197/278875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_11 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996454394927959826767133040960700565336269057176294051969595100993928072994795208360763450239008205373088097029424582355822028011248984225825994001579344020719346220452153752637534827645346632801574549223764917672620550609325006524180717347373186 (-641828723135862913947/139437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_12 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996187049224290939755217983667233728268751256998224483594094818445858795678301796026820935146291711687039281087559106647274656757418245925197561583988826048490030011360565014837196073329076342082616428852630766912037831184035087806635890036387970 (-2567143154428330867707/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_13 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996188533899379706461535466279336817208592709291371229388607669162538047429467279928887619194510426405026242778148829472281867867526301124765554773373766742261425710422535868878336403225723779743592195099771745779663304607068470624192434541469826 (-2567144229846619243407/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_14 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996104141841713701789150359214860063163367098047624305785774574899428691367624503259671017658359280196630345476395790241134692194108346762741239043098800879455302344568491219693921255242676904657192287640571215695814256677172200203726843210682498 (-641772483305219636147/139437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_15 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3997441235017094460611362051587899638038298599829829392986331020745146974452545938281397413942296842088684197139354773329301021351190878439656209488692296825580273819689137232813506543688569317715167324454258882170912326140394555555637826785857797 (-205435910304614631976881/44620000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_16 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996024412184764599098683239106174492713959690145344880867203273296907305436595079731856065171531478837636319736474655051393116352261084435359292932222120737119538105556127463291585617818342030510053600917313187419689974247865454900217738577531136 (-1283519340764146077019/278875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_17 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3996080074477119841185683309439659485740462545858774149665631288959931259624625119510202218465698893123920701875654250671409565293279204961967458019573776379990245393838128784457407843379374427157735140247962300022852739732576903701389520182399235 (-2567074449084379413057/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_18 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3984027690483552185889366248516712857401170569801713325847836422057172817544315149346311285219721490784047741012014329373736596982575948236954320512515280602809390473868474799684553025680426998917746938907867099667247991839577771743033579018604806 (-2559332052181610241657/557750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0710_19 : ReplayLeaf 157 7 := (decodeReplayLeaf 16 3995821089838424045495388524884819168225523233160134512537952415205271760752064064135523684869446828551870233384150407816071124483729167938129680763565923972208105263367734223896508634205882725617717172691611732089714083577379395428112958340104322 (-205352647935037008412881/44620000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0710 : ChartTree 157 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band3Box0710_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0710_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band3Box0710_2)
                    (.leaf leaf_relativeHlawka330Band3Box0710_3))))
              (.leaf leaf_relativeHlawka330Band3Box0710_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0710_5)
              (.leaf leaf_relativeHlawka330Band3Box0710_6)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0710_7)
              (.leaf leaf_relativeHlawka330Band3Box0710_8))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0710_9)
              (.leaf leaf_relativeHlawka330Band3Box0710_10))))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0710_11)
            (.leaf leaf_relativeHlawka330Band3Box0710_12))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0710_13)
            (.leaf leaf_relativeHlawka330Band3Box0710_14))))
      (.leaf leaf_relativeHlawka330Band3Box0710_15))
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0710_16)
          (.leaf leaf_relativeHlawka330Band3Box0710_17))
        (.leaf leaf_relativeHlawka330Band3Box0710_18))
      (.leaf leaf_relativeHlawka330Band3Box0710_19))

private def supportIndex_relativeHlawka330Band3Box0710 {n : ℕ} (start : ℕ) (h : start+n≤157)
    (j : Fin n) : Fin 157 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0710_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0710.support (supportIndex_relativeHlawka330Band3Box0710 0 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0710_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0710.support (supportIndex_relativeHlawka330Band3Box0710 64 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0710_through157 : ∀ j : Fin 29, ((model_relativeHlawka330Band3Box0710.support (supportIndex_relativeHlawka330Band3Box0710 128 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0710 : ∀ j, ((model_relativeHlawka330Band3Box0710.support j).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0710 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0710_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0710 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0710_through128 a
    rwa [hEq] at hValid
  by_cases ht157 : j.val<157
  · let a : Fin 29 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0710 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0710_through157 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0710_0_valid : leaf_relativeHlawka330Band3Box0710_0.Valid model_relativeHlawka330Band3Box0710 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0710_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_1_valid : leaf_relativeHlawka330Band3Box0710_1.Valid model_relativeHlawka330Band3Box0710 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0710_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_2_valid : leaf_relativeHlawka330Band3Box0710_2.Valid model_relativeHlawka330Band3Box0710 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0710_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_3_valid : leaf_relativeHlawka330Band3Box0710_3.Valid model_relativeHlawka330Band3Box0710 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0710_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_4_valid : leaf_relativeHlawka330Band3Box0710_4.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0710_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_5_valid : leaf_relativeHlawka330Band3Box0710_5.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0710_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_6_valid : leaf_relativeHlawka330Band3Box0710_6.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0710_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_7_valid : leaf_relativeHlawka330Band3Box0710_7.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0710_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_8_valid : leaf_relativeHlawka330Band3Box0710_8.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0710_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_9_valid : leaf_relativeHlawka330Band3Box0710_9.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0710_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_10_valid : leaf_relativeHlawka330Band3Box0710_10.Valid model_relativeHlawka330Band3Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0710_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_11_valid : leaf_relativeHlawka330Band3Box0710_11.Valid model_relativeHlawka330Band3Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0710_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_12_valid : leaf_relativeHlawka330Band3Box0710_12.Valid model_relativeHlawka330Band3Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0710_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_13_valid : leaf_relativeHlawka330Band3Box0710_13.Valid model_relativeHlawka330Band3Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0710_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_14_valid : leaf_relativeHlawka330Band3Box0710_14.Valid model_relativeHlawka330Band3Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0710_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_15_valid : leaf_relativeHlawka330Band3Box0710_15.Valid model_relativeHlawka330Band3Box0710 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0710_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_16_valid : leaf_relativeHlawka330Band3Box0710_16.Valid model_relativeHlawka330Band3Box0710 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0710_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_17_valid : leaf_relativeHlawka330Band3Box0710_17.Valid model_relativeHlawka330Band3Box0710 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0710_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_18_valid : leaf_relativeHlawka330Band3Box0710_18.Valid model_relativeHlawka330Band3Box0710 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0710_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0710_19_valid : leaf_relativeHlawka330Band3Box0710_19.Valid model_relativeHlawka330Band3Box0710 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0710) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0710_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0710 : tree_relativeHlawka330Band3Box0710.Valid model_relativeHlawka330Band3Box0710 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0710_0_valid,⟨leaf_relativeHlawka330Band3Box0710_1_valid,⟨leaf_relativeHlawka330Band3Box0710_2_valid,leaf_relativeHlawka330Band3Box0710_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0710_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0710_5_valid,leaf_relativeHlawka330Band3Box0710_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0710_7_valid,leaf_relativeHlawka330Band3Box0710_8_valid⟩,⟨leaf_relativeHlawka330Band3Box0710_9_valid,leaf_relativeHlawka330Band3Box0710_10_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0710_11_valid,leaf_relativeHlawka330Band3Box0710_12_valid⟩,⟨leaf_relativeHlawka330Band3Box0710_13_valid,leaf_relativeHlawka330Band3Box0710_14_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0710_15_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0710_16_valid,leaf_relativeHlawka330Band3Box0710_17_valid⟩,leaf_relativeHlawka330Band3Box0710_18_valid⟩,leaf_relativeHlawka330Band3Box0710_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0710 (p : ℝ) (hpa : (2231/640 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (848243543/669300000 : ℝ) (1171772367/557750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0710.orders model_relativeHlawka330Band3Box0710.signs := by
    simpa only [model_relativeHlawka330Band3Box0710,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0710.orders model_relativeHlawka330Band3Box0710.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0710.orders model_relativeHlawka330Band3Box0710.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0710.caps j).Valid (2231/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0710_0_valid
    · exact cap_relativeHlawka330Band3Box0710_1_valid
    · exact cap_relativeHlawka330Band3Box0710_2_valid
    · exact cap_relativeHlawka330Band3Box0710_3_valid
    · exact cap_relativeHlawka330Band3Box0710_4_valid
    · exact cap_relativeHlawka330Band3Box0710_5_valid
    · exact cap_relativeHlawka330Band3Box0710_6_valid
  have hExtra : model_relativeHlawka330Band3Box0710.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0710.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0710,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0710.signs i (model_relativeHlawka330Band3Box0710.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0710 p (2231/640 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n128,support_relativeHlawka330Band3Box0710,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0710 valid_relativeHlawka330Band3Box0710
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2231/640 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (848243543/669300000 : ℝ) (1171772367/557750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0710 p ha hb X h he ht

#print axioms solution
