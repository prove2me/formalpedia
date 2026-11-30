-- Prove2me | solution 1 for Hlawka330.b3r66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:50:44.16225+00:00
-- url     : https://prove2.me/submissions/eb0ed5ef-b483-4c5d-9688-fa72c5aa639e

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (557/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (137696633399/625000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (301478895041/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (762696633399/625000000000 : ℝ) ^ (557/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(762696633399/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(557/160:ℚ)) ⟨762696633399, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13710540609589/10000000000000 : ℝ) ^ (557/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13710540609589/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(557/160:ℚ)) ⟨13710540609589, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (557/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4864458283/3843300000:ℚ),(6735311427/3202750000:ℚ),(727283/1000000:ℚ),(137696633399/625000000000:ℚ),(301478895041/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0660_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(82477/50000000:ℚ),(229671/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_0_valid : cap_relativeHlawka330Band3Box0660_0.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_0) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(82477/50000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_1_valid : cap_relativeHlawka330Band3Box0660_1.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_1) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(334483/20000000:ℚ),(164869/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_2_valid : cap_relativeHlawka330Band3Box0660_2.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_2) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(229671/25000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_3_valid : cap_relativeHlawka330Band3Box0660_3.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_3) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495289185537/2500000000000:ℚ),(114777/12500000:ℚ),(334483/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_4_valid : cap_relativeHlawka330Band3Box0660_4.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_4) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(229671/25000000:ℚ),(229671/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_5_valid : cap_relativeHlawka330Band3Box0660_5.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_5) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1245291710573/1250000000000:ℚ),(417891/25000000:ℚ),(417891/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_6_valid : cap_relativeHlawka330Band3Box0660_6.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_6) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0660_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495289185537/2500000000000:ℚ),(334483/20000000:ℚ),(114777/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0660_7_valid : cap_relativeHlawka330Band3Box0660_7.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0660_7) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0660 : ChartReplay 128 115 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n128 (by decide) (279/199:ℚ) 9189177635064272761094783549846358003723965327015545130820804203621605427259954077466740442829390764162645748074041025185476057538305451353693585288033117278165312554872660277874491011977113068323200471400690061410962169591972178363198412921455990602711479769217921088612008204442195770178245860448748064805688228715404522766841051351755926569217441160692043697133721749359234579343283831250950978445562137875660265585369262421204803778690250775148973266091689447791021231806498777915942021317743894691065043796872730671770830210774886999045255328693126357498175967917062746284215231279502754076032327506257972950226657031925281037428427849696198987334507421892490780285089441167527244305390637801121560948213260237206509782031570940820671507976875177243810129441970828303099456961613052538886972608405401270772385797900557098128987514579434233085865883722023729842013978796108741230612258604776705301952957811957333976133666149860260914798567945321658939197938092261220815152387313994229896600081709771670098190678398813155566112633351468522637655342858055925095028883271284400941512822095746751841054097970721860782319198503197270616920330003034222051978391942085463016823016146654450625191769933150072415818880498744094073230902414031609563944194681253909253666379803005647654550782703167201988290543841756369874217920181269937211913389526216321937329970560839432905155093051942386541542874738690082494423352377295697995674282866266170631204437795387646795656660493479491552531529515969380672842325686872818281661982950755534790062440951162188731213067037868671884135179227408978793898755504448044366018445945501491587136547848631508113946272806271208648414894479657347535812431861368618550329279258421907096643346927388775262247539534391752557705240057427197202998779313753923062707706530412163592121364726906028150746415951192275574811999540073877222997047451524543548913443979131096844198491545343582048985415487662958940506834268068095134164993684635726042245771436737832223261077568202365253656866492608589123925339766291605979806269234424338275068596599277577851596216472893914387402145422195268978078960086506614578236687823623689534207211407317249430574569491487887692324556103585532383004861929693562915917756142688834838787000362203130697441437074408931789031860186542901609880077270662045204775154054100127725998926645651387453950214964787092466703256951983306303200487275110548735107403757600995377614958564521978564362468631879686829664960430566812564963894102939689922633141350523920808162429317633096511229031659712701584576982997237297510119582662533752857695682336661052228030376433471493239501903520103682354900529291517096143104455483135779511570164193405426922426269528379312066147764680690134442346462162087146620487852453311102007445191096868184640094304281523946869267049395307196047218193887600069338988247730789508273412095627772141881517128753651862624406684419152123300353844092240656465747926581179050444961529946927351619530429526069244658098393 j.val
  caps := ![cap_relativeHlawka330Band3Box0660_0,cap_relativeHlawka330Band3Box0660_1,cap_relativeHlawka330Band3Box0660_2,cap_relativeHlawka330Band3Box0660_3,cap_relativeHlawka330Band3Box0660_4,cap_relativeHlawka330Band3Box0660_5,cap_relativeHlawka330Band3Box0660_6,cap_relativeHlawka330Band3Box0660_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0660_0 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987241543205544097847163795751806253540475005932656599218442464828459369702635072447849676175698838261420714734105223747192609303616930274270680979162149816263061538177238713202595787194003024444640653615665368225077212424974959864420018291064961 (-1470822543671742324785139/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_1 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987343959739723381509944439293849709875041933762245481567289887146757686521635912281881886101563286853686355943813718641067781856639433583984626926336701561744529664679984347666231436606772300193507199625232974390399471611016659783538112815116417 (-2941720729739260427807361/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_2 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3988140787464452487911234005511033169835986271129110683392285274432714465553093806418267060388097308498306798419104045277122029025982031981744382208182111445427095272954653352979757740526701015034663969487026946414638275796179687910897159505850497 (-735577150944618975865683/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_3 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987627402446984150929814009412634054108692377755101405387305110207681622112745208689354200616058470315090569886938687806194819174657711042163887993257136307991707640908658314712539039065386675642708257954124967641757280328210372237747846539595905 (-2941929800464186051949907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_4 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3979297177041257531758162463378317026022310136276273737677120227387098952483548292269679748631509234181829218748478988139392243171899600546646941044630328008924942208845560207122773485068200116617396048066899089333035468712756389547474713367556225 (-1467892028147152315275621/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_5 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3988349188962411628438098405932379685269661241961197987114965899428958176165704817405813546989115572069253808686485060360617331108592394610260615291680666343272403541520166639548111160319153602491380362956774835735253355053443704269952648616980609 (-147123116816815174779/32027500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_6 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3988598484142634549637021246978954847714532156828319752783200364485774079716523602063377627391880990065503092420560483128925482403384020255660782296942889063264052584300292305311511468456501085070934748171357708814647365510187515095793524939317506 (-1471323116401337956852407/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_7 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987771259648986574647965321225617363750986686159244677738462085657151275838311960144517212821034245025235668724157036947674531180478220703712824475533106985399890986720489137982031575269619653453910456833402610154648171730768900286716220987040002 (-117681438798303064256313/25622000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_8 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987623573548071151162407627002972534982810147641210893363178640444701228114188087656669543216505421506764568026592819812863520970914059571767910543736017473714458690647932628239620026933769980334019135514534257711563614581306046254861611034894594 (-1470963517256740776464907/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_9 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3988505001705917352844730002689661946070520755854709491085655903247438396870810848590283043016975725654111313993166816166155960211749861132586178628729171396223529475187585770825602668966448272004398293508845581605136951346452352382803511719911686 (-2942577238915415016082731/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_10 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987451872176424323311919284940181454709402946018074898217486598929570057219328218140738346656184973175940026595972454572106041084829511681786873663224820591378399626017436458368407652161241063475618101603456072685882618312688441853613309199933570 (-2941800345821725206322731/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_11 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987575022067981467715793844116636602041996232752102071313504912220076355372840922607661980638456032412359424751974454700851758913905192319475406838384426779767335192057880688484724206785050052844383629023299043386794147735945229080941992472895750 (-2941891153581741592229907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_12 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3986652934650254156479073994448155488678363294814269537932234734798115816593652980018865105602903000363114563433385240361047177451620848249695887906886675967300342709259991605276772870023635890502289663605660459227340724361440720449153902090543367 (-147060544664149546659/32027500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_13 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987282254559287788691254390707221426540459977088258851138075991994252380749982607175034271406389330460397657994456200961142304690313034564696027714058363850250233357586283232671821350646179281133509895914075592309279520735333383085572208748552450 (-2941675179580689254789907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_14 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3987314552754197192062074310314634970228512723611717835901878645308617067210364718471002140399761761450948441445001046057797279651773596459954533811682553873351660514381725018901821938915454423326338642026206033093024393714223989232916295105011974 (-735424760361330628975893/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0660_15 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3984131852162135300279325530406799183704657832607998999992655693124535985335346508044662664093325513382524045399457895487990605705939079986308880159614253826829821459153187555813333191594894717891747877526082984362278098722499683536489045537743111 (-183709431260353694537991/40034375000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0660 : ChartTree 115 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0660_0)
            (.leaf leaf_relativeHlawka330Band3Box0660_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0660_2)
            (.leaf leaf_relativeHlawka330Band3Box0660_3)))
        (.leaf leaf_relativeHlawka330Band3Box0660_4))
      (.leaf leaf_relativeHlawka330Band3Box0660_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0660_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0660_7)
              (.leaf leaf_relativeHlawka330Band3Box0660_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0660_9)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0660_10)
              (.leaf leaf_relativeHlawka330Band3Box0660_11))))
        (.leaf leaf_relativeHlawka330Band3Box0660_12))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0660_13)
          (.leaf leaf_relativeHlawka330Band3Box0660_14))
        (.leaf leaf_relativeHlawka330Band3Box0660_15)))

private def supportIndex_relativeHlawka330Band3Box0660 {n : ℕ} (start : ℕ) (h : start+n≤115)
    (j : Fin n) : Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0660_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0660.support (supportIndex_relativeHlawka330Band3Box0660 0 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0660_through115 : ∀ j : Fin 51, ((model_relativeHlawka330Band3Box0660.support (supportIndex_relativeHlawka330Band3Box0660 64 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0660 : ∀ j, ((model_relativeHlawka330Band3Box0660.support j).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0660 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0660_through64 a
    rwa [hEq] at hValid
  by_cases ht115 : j.val<115
  · let a : Fin 51 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0660 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0660_through115 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0660_0_valid : leaf_relativeHlawka330Band3Box0660_0.Valid model_relativeHlawka330Band3Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0660_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_1_valid : leaf_relativeHlawka330Band3Box0660_1.Valid model_relativeHlawka330Band3Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0660_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_2_valid : leaf_relativeHlawka330Band3Box0660_2.Valid model_relativeHlawka330Band3Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0660_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_3_valid : leaf_relativeHlawka330Band3Box0660_3.Valid model_relativeHlawka330Band3Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0660_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_4_valid : leaf_relativeHlawka330Band3Box0660_4.Valid model_relativeHlawka330Band3Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0660_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_5_valid : leaf_relativeHlawka330Band3Box0660_5.Valid model_relativeHlawka330Band3Box0660 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0660_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_6_valid : leaf_relativeHlawka330Band3Box0660_6.Valid model_relativeHlawka330Band3Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0660_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_7_valid : leaf_relativeHlawka330Band3Box0660_7.Valid model_relativeHlawka330Band3Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0660_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_8_valid : leaf_relativeHlawka330Band3Box0660_8.Valid model_relativeHlawka330Band3Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0660_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_9_valid : leaf_relativeHlawka330Band3Box0660_9.Valid model_relativeHlawka330Band3Box0660 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0660_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_10_valid : leaf_relativeHlawka330Band3Box0660_10.Valid model_relativeHlawka330Band3Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0660_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_11_valid : leaf_relativeHlawka330Band3Box0660_11.Valid model_relativeHlawka330Band3Box0660 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0660_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_12_valid : leaf_relativeHlawka330Band3Box0660_12.Valid model_relativeHlawka330Band3Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0660_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_13_valid : leaf_relativeHlawka330Band3Box0660_13.Valid model_relativeHlawka330Band3Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0660_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_14_valid : leaf_relativeHlawka330Band3Box0660_14.Valid model_relativeHlawka330Band3Box0660 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0660_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0660_15_valid : leaf_relativeHlawka330Band3Box0660_15.Valid model_relativeHlawka330Band3Box0660 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0660) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0660_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0660 : tree_relativeHlawka330Band3Box0660.Valid model_relativeHlawka330Band3Box0660 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0660_0_valid,leaf_relativeHlawka330Band3Box0660_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0660_2_valid,leaf_relativeHlawka330Band3Box0660_3_valid⟩⟩,leaf_relativeHlawka330Band3Box0660_4_valid⟩,leaf_relativeHlawka330Band3Box0660_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0660_6_valid,⟨leaf_relativeHlawka330Band3Box0660_7_valid,leaf_relativeHlawka330Band3Box0660_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0660_9_valid,⟨leaf_relativeHlawka330Band3Box0660_10_valid,leaf_relativeHlawka330Band3Box0660_11_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0660_12_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0660_13_valid,leaf_relativeHlawka330Band3Box0660_14_valid⟩,leaf_relativeHlawka330Band3Box0660_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0660 (p : ℝ) (hpa : (557/160 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0660.orders model_relativeHlawka330Band3Box0660.signs := by
    simpa only [model_relativeHlawka330Band3Box0660,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0660.orders model_relativeHlawka330Band3Box0660.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0660.orders model_relativeHlawka330Band3Box0660.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0660.caps j).Valid (557/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0660_0_valid
    · exact cap_relativeHlawka330Band3Box0660_1_valid
    · exact cap_relativeHlawka330Band3Box0660_2_valid
    · exact cap_relativeHlawka330Band3Box0660_3_valid
    · exact cap_relativeHlawka330Band3Box0660_4_valid
    · exact cap_relativeHlawka330Band3Box0660_5_valid
    · exact cap_relativeHlawka330Band3Box0660_6_valid
    · exact cap_relativeHlawka330Band3Box0660_7_valid
  have hExtra : model_relativeHlawka330Band3Box0660.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0660.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0660,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0660.signs i (model_relativeHlawka330Band3Box0660.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0660 p (557/160 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n128,support_relativeHlawka330Band3Box0660,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0660 valid_relativeHlawka330Band3Box0660
private def cap_relativeHlawka330Band3Box0661_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(164869/100000000:ℚ),(334483/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0661_4_valid : cap_relativeHlawka330Band3Box0661_4.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0661_4) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0661_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(334483/20000000:ℚ),(29533/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0661_5_valid : cap_relativeHlawka330Band3Box0661_5.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0661_5) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(128584111/2000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(128584111/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0661_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1247433248073/1250000000000:ℚ),(1672339/100000000:ℚ),(60041/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0661_6_valid : cap_relativeHlawka330Band3Box0661_6.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0661_6) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(128584111/2000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(128584111/2000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0661 : ChartReplay 128 95 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n128 (by decide) (279/199:ℚ) 70413712914754510545411515058784779692940233447093724676563619636086907100178268404767635842888943895799585341021558045452674905661007945055189055315321411892147156445947252811650126341192307840699767259448592755579964026509151057374730238811066599164982602321478115280475826031257008642346670971284878316650839130036477527935370004836473189733073643368691036184999579902500313346369570330949469166923002047529360580142830316171954101535240638677457228108283150831472383627334212531388614858483591446627745429372706309641901267753547440819115110873427582924448303821016848881563183097460145443159101160116672637241393605582873493944139284597689301963416883994831648997248959189045585264796791434264350952229832477625359102149504602947311458105482706782073625277154316092934494863030968655816082231951420088533006617027339439867929250325219557414273966349475045386116753097570045363429658252988861357787963788200092399333037635024922473071109268542928859524045156647963404815549298727493301678697558896346518528340853637989645279751300736408391655061787473187481541516968184243152672359289272833903123665822003956126036042923062716472082300237794189397576966658503374924184421388222398938056572972069521275580759676799375935518747185364844839381880862784636198544554361741730206262894967814499368567676977505543709929580371384243176689662683776553155062283120190465363537721865405510772983175633380811670308024788936735693580151921955736139773097438475925982272345868557756543321826831975592647650237174073732986855825152797037020506707016611339494845287465080705642930903322992158951446358816944852155964705152751589813684072284403738456440416492256529793876091923018056874729867097806990831943951736480738442468996445397523710816329904623693046026859293268509277776739267063611561961778472721529559427816172618486529550230886316885935507343793553563640838355127871292985067380536803425352222937106441593653538382804042821178463004242122562743358427448799873944972037598015517112766546009702068645094443606642710241066986961851615574658663783195728874835580885386265311616902389252549286662870517922183567447492360702938544099670006022279573271258741208312943848323481440662847448927477522198783167620318468203969804996989157296724898325435789581954442876530307166308607855617890419357629447154469190742755014531235504950963770707547316874002746921064313336102759785944011859445043525476120547242866092870911741164979634194628594773176402365858793837056490848 j.val
  caps := ![cap_relativeHlawka330Band3Box0660_5,cap_relativeHlawka330Band3Box0660_0,cap_relativeHlawka330Band3Box0660_1,cap_relativeHlawka330Band3Box0660_2,cap_relativeHlawka330Band3Box0661_4,cap_relativeHlawka330Band3Box0661_5,cap_relativeHlawka330Band3Box0661_6,cap_relativeHlawka330Band3Box0660_6,cap_relativeHlawka330Band3Box0660_7,cap_relativeHlawka330Band3Box0660_3,cap_relativeHlawka330Band3Box0660_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0661_0 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988517426092184729406958861369605296819168274232208211441462739769790777331285685771549434324991956290431342375844606535820375892073243258649275358867516265175868984926770743020225144366605871094808125794111510667148792175967418438269714191245568 (-2942586410630149896944907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_1 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988209655551017151600415107888463677505028489389466724592856053834504497083961270450995717743293973369274561396411185049703857923351174438665636702834792594474478625368984113727442901971980232301676782043774136458597206907393211869370699851653378 (-2942359390915426608227361/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_2 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3983861042216593398734880862618868740079417869853138459700954503924560946168370456170104574891254962558167246913641938587853219632404107741573745783827595122668856120793949067545981657280691434413729883681187256536149030657135223397028630278205570 (-117566044938824803581687/25622000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_3 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988526282048854120800598881368215097194904318529161152209651762260128119800914431229249616287061397510057262766746059656373569396782337795629849490493879288472862486552465061713647812276568464954605377006098833989737005525609292661226773243388162 (-2942592966604486057884907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_4 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988784120622568641580132899700362779017406903953539122206451839374280439869577131939727731683784495318649732240605108828741895026162975917849218821388591582480999765998499766591759978075881794343806211514705517532747085118951921876683722897907970 (-588556629706818540242037/128110000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_5 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3984737469363614486378229348540029321110375271337754985888761256601443849401066163324122554875718474503879289775476731042416582612957772661150743958024140172761707139439736201370466662288971239074071917355444152203743474266078747561288095368069250 (-1469898858079683648287407/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_6 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3987919388547736244401076580169724874066705397049515228086432120203899295888114958671578350366326658634694385122603799925698258883468155799244851296330351508374991556695309505512088536613939306090486267347560746068740127566548805792420197937078529 (-2942145239483082717372639/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_7 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988356716525580154549449329627413849805242150047930619056254079605481193800634967888895307062509946894897140561860079386390492370801712537595365618270473541735279608944118657090645999072784754495561921093467722567693496138982440122705143278231809 (-2942467859922692343139907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_8 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988222366453529869918603096177572509624447958654659893030544907435741636559763365206177632450955340323444080461134639335828674856353766595555893929941897986271716633676806003595652280144322760259254643111339800697878426612740768821650237035843712 (-1471184374041259914323121/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_9 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3987011314379089745581640921706943411024756184089820121475948554241581576164072566700036474493729794319328742641455387535306897858056637810516083296045325636052859912752037255538372437569441486731483563262641726539820322260500041124485145094832256 (-735368828433837057153563/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_10 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3987466145894819636190499770851963053265915088722922695800560297525705612926929028081422245597954502178713003154342842798383034101673112556910483889699249158773932573370952943305181891451989367446175441441966445690424223368428457219921632101294345 (-1470905420111249666239907/320275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_11 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988072752879692071289705546123743781448666045341185500382337375388076387171768846679122679668257818656364862988538840946159537370450515746727683107871752694749617659244201483592500828274212754268371515803297961918044458999076929750530841162178825 (-2942258399123668710997083/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_12 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988586476507269426713019895339727788933141912111327171590511181135610199396143984524126696952827170006206983345990479922610402937926320899037932975424807813774808905237426252170161795071957658663983141268096875471251744704133231374623747471728905 (-735659335622632014696063/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0661_13 : ReplayLeaf 95 11 := (decodeReplayLeaf 16 3988276882680905450150661685009675753542337798005124059213713382958127075236809894061946289043194251111369519625088749964336285868346432155940400958221408904977521165759642648474338647898363855833674603606958944018771927313748248204513074150531202 (-735602238025401493675357/160137500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0661 : ChartTree 95 11 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0661_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0661_1)
              (.leaf leaf_relativeHlawka330Band3Box0661_2))
            (.split 0 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0661_3)
                (.leaf leaf_relativeHlawka330Band3Box0661_4))
              (.leaf leaf_relativeHlawka330Band3Box0661_5)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0661_6)
            (.leaf leaf_relativeHlawka330Band3Box0661_7)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0661_8)
          (.leaf leaf_relativeHlawka330Band3Box0661_9)))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0661_10)
            (.leaf leaf_relativeHlawka330Band3Box0661_11))
          (.leaf leaf_relativeHlawka330Band3Box0661_12))
        (.leaf leaf_relativeHlawka330Band3Box0661_13)))

private def supportIndex_relativeHlawka330Band3Box0661 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0661_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0661.support (supportIndex_relativeHlawka330Band3Box0661 0 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0661_through95 : ∀ j : Fin 31, ((model_relativeHlawka330Band3Box0661.support (supportIndex_relativeHlawka330Band3Box0661 64 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0661 : ∀ j, ((model_relativeHlawka330Band3Box0661.support j).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0661 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0661_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0661 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0661_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0661_0_valid : leaf_relativeHlawka330Band3Box0661_0.Valid model_relativeHlawka330Band3Box0661 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0661_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_1_valid : leaf_relativeHlawka330Band3Box0661_1.Valid model_relativeHlawka330Band3Box0661 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0661_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_2_valid : leaf_relativeHlawka330Band3Box0661_2.Valid model_relativeHlawka330Band3Box0661 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0661_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_3_valid : leaf_relativeHlawka330Band3Box0661_3.Valid model_relativeHlawka330Band3Box0661 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0661_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_4_valid : leaf_relativeHlawka330Band3Box0661_4.Valid model_relativeHlawka330Band3Box0661 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0661_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_5_valid : leaf_relativeHlawka330Band3Box0661_5.Valid model_relativeHlawka330Band3Box0661 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0661_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_6_valid : leaf_relativeHlawka330Band3Box0661_6.Valid model_relativeHlawka330Band3Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0661_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_7_valid : leaf_relativeHlawka330Band3Box0661_7.Valid model_relativeHlawka330Band3Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0661_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_8_valid : leaf_relativeHlawka330Band3Box0661_8.Valid model_relativeHlawka330Band3Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0661_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_9_valid : leaf_relativeHlawka330Band3Box0661_9.Valid model_relativeHlawka330Band3Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0661_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_10_valid : leaf_relativeHlawka330Band3Box0661_10.Valid model_relativeHlawka330Band3Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0661_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_11_valid : leaf_relativeHlawka330Band3Box0661_11.Valid model_relativeHlawka330Band3Box0661 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0661_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_12_valid : leaf_relativeHlawka330Band3Box0661_12.Valid model_relativeHlawka330Band3Box0661 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0661_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0661_13_valid : leaf_relativeHlawka330Band3Box0661_13.Valid model_relativeHlawka330Band3Box0661 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0661) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0661_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0661 : tree_relativeHlawka330Band3Box0661.Valid model_relativeHlawka330Band3Box0661 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0661_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0661_1_valid,leaf_relativeHlawka330Band3Box0661_2_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0661_3_valid,leaf_relativeHlawka330Band3Box0661_4_valid⟩,leaf_relativeHlawka330Band3Box0661_5_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0661_6_valid,leaf_relativeHlawka330Band3Box0661_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0661_8_valid,leaf_relativeHlawka330Band3Box0661_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0661_10_valid,leaf_relativeHlawka330Band3Box0661_11_valid⟩,leaf_relativeHlawka330Band3Box0661_12_valid⟩,leaf_relativeHlawka330Band3Box0661_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0661 (p : ℝ) (hpa : (557/160 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0661.orders model_relativeHlawka330Band3Box0661.signs := by
    simpa only [model_relativeHlawka330Band3Box0661,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0661.orders model_relativeHlawka330Band3Box0661.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0661.orders model_relativeHlawka330Band3Box0661.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0661.caps j).Valid (557/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0660_5_valid
    · exact cap_relativeHlawka330Band3Box0660_0_valid
    · exact cap_relativeHlawka330Band3Box0660_1_valid
    · exact cap_relativeHlawka330Band3Box0660_2_valid
    · exact cap_relativeHlawka330Band3Box0661_4_valid
    · exact cap_relativeHlawka330Band3Box0661_5_valid
    · exact cap_relativeHlawka330Band3Box0661_6_valid
    · exact cap_relativeHlawka330Band3Box0660_6_valid
    · exact cap_relativeHlawka330Band3Box0660_7_valid
    · exact cap_relativeHlawka330Band3Box0660_3_valid
    · exact cap_relativeHlawka330Band3Box0660_4_valid
  have hExtra : model_relativeHlawka330Band3Box0661.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0661.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0661,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0661.signs i (model_relativeHlawka330Band3Box0661.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0661 p (557/160 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n128,support_relativeHlawka330Band3Box0661,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0661 valid_relativeHlawka330Band3Box0661
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (557/160 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0660 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0661 p ha hb X h he ht

#print axioms solution
