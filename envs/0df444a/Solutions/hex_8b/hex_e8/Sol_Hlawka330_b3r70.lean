-- Prove2me | solution 1 for Hlawka330.b3r70
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:54:13.513134+00:00
-- url     : https://prove2.me/submissions/3e3c0d2f-6330-4764-97bc-839d49ac06fb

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (223/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1100483589301/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1505693468791/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6100483589301/5000000000000 : ℝ) ^ (223/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6100483589301/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(223/64:ℚ)) ⟨6100483589301, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13706660647393/10000000000000 : ℝ) ^ (223/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13706660647393/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(223/64:ℚ)) ⟨13706660647393, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (223/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1949234537/1538700000:ℚ),(2694759153/1282250000:ℚ),(727283/1000000:ℚ),(1100483589301/5000000000000:ℚ),(1505693468791/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0700_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_0_valid : cap_relativeHlawka330Band3Box0700_0.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_0) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(29267/100000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_1_valid : cap_relativeHlawka330Band3Box0700_1.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_1) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(29267/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_2_valid : cap_relativeHlawka330Band3Box0700_2.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_2) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(127474827/2000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(127474827/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998319106863/10000000000000:ℚ),(29821/10000000:ℚ),(163731/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_3_valid : cap_relativeHlawka330Band3Box0700_3.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_3) (p:=(223/64:ℚ)) (caps:=![⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9998319106863/10000000000000:ℚ),(163731/100000000:ℚ),(29821/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_4_valid : cap_relativeHlawka330Band3Box0700_4.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_4) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(127474827/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(127474827/2000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981245882221/10000000000000:ℚ),(32731/20000000:ℚ),(416017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_5_valid : cap_relativeHlawka330Band3Box0700_5.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_5) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981245882221/10000000000000:ℚ),(416017/25000000:ℚ),(32731/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_6_valid : cap_relativeHlawka330Band3Box0700_6.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_6) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(913903/100000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_7_valid : cap_relativeHlawka330Band3Box0700_7.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_7) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(913903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_8_valid : cap_relativeHlawka330Band3Box0700_8.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_8) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(249531147189/250000000000:ℚ),(416017/25000000:ℚ),(5709/625000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_9_valid : cap_relativeHlawka330Band3Box0700_9.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_9) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(249531147189/250000000000:ℚ),(5709/625000:ℚ),(416017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_10_valid : cap_relativeHlawka330Band3Box0700_10.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_10) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0700_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000159/10000000000000:ℚ),(913903/100000000:ℚ),(913903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0700_11_valid : cap_relativeHlawka330Band3Box0700_11.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0700_11) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0700 : ChartReplay 128 68 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n128 (by decide) (279/199:ℚ) 73941977945632414893410041112072398157618485513841555801730782106176659936357115447186394864270005433579232777582247681323303206583633988713457861744517302955118471471959450747141952846680739445244976403838738908516466461511131114227014061284469598304190857444142131820043324762538975314239263019613032892141904874699471321219579674214752379656452260559624872086538978117002604208846906059482076835193197731897329721418366286526104502961859523971663681516808706458400463526507041758586918712172206902440815220755376400636247944604758483254317425292833768971045144083101746630193296924724229098221955204142233811658488889129969652668205963955770064655897436123685727958201599106153652871976624574776715958925945099164194342057522943036111891682931591004244368475723602949415044757041281935257996743467736224332545732709140617310170456553447208631639092410742424710137408346419981116263685365275958908119496884038950251156526395566461357326473001036576804538689662754594257133262824448119500270438636517868475275430159452076978833064972153967680526189680541575118499725619806644908473774993085059326988394406811008896623176958648974631745197654764288393953708038785469717089113324018028753028050519593793237669327739650207325592931242601684777743533161909950341003266314707808279724838126548509751809352491458160400659985331800926388415858932603788062129388976240545036994343571262795834118350415256638282874168577829713132827649299202952167530356529916025475109056930988491017677425444826948675507047433347915521868440672620767189472458349835200482697375047843301673120843283658781924670020793814353933050001194805516654131785959161209974739653126473968685316058719377174817056486848834693129165328008953751916981852503738555333842058207620813792445935105760045 j.val
  caps := ![cap_relativeHlawka330Band3Box0700_0,cap_relativeHlawka330Band3Box0700_1,cap_relativeHlawka330Band3Box0700_2,cap_relativeHlawka330Band3Box0700_3,cap_relativeHlawka330Band3Box0700_4,cap_relativeHlawka330Band3Box0700_5,cap_relativeHlawka330Band3Box0700_6,cap_relativeHlawka330Band3Box0700_7,cap_relativeHlawka330Band3Box0700_8,cap_relativeHlawka330Band3Box0700_9,cap_relativeHlawka330Band3Box0700_10,cap_relativeHlawka330Band3Box0700_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0700_0 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3993946882891089234890433313915178923293073550901677536489586657954679127181942178651724833026524906896602737465147645265451716440513562614796800602249936097173901066612819807968982171739781410904897327322912520508304157698771509895766145631392000 (-2359389785797295445680421/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_1 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3994143615363789975761395684279952063131111007912998192235318029738792168276451213828812145378953040310691039247992891561011172459780295833265100719507039364896851197165670183639961621213115913858984818782761937084084592083750959903676749334229123 (-2359505960031441638936807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_2 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3994562840724325762188605569856409822912116370347427437275332051039794677879358801475994131169859699287748372670586914422025299790107761377737125239814330345672270765376684896244935543392564006028471012114662846378014910513580537169376667366461700 (-11798768068503591623679177/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_3 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3990385355729058474520615362236668234503084820231645385029947511594998692470147167794220548645104341463903332189972946231134261056413891101888124081642824611580633273820998270587936286073934787667183782630695659606804876577928276841764604086456576 (-11786428945905613951481127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_4 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3993483742404248591376341206969629509310617840674819669517675595081865667948429452103686223806342789093795023618514151273759078302893997428996827331205019555531095311951945369628013039695335762091715177206292956179564557661587535936188418374111488 (-2359116129898675380216807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_5 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3989515362174087552030019547359292117840898541166339959375716386383309840513619203153891890236490297981956252805583874178961523569944230221409968192314755820139301766266491936404855466646682174690189369251011766973229890374088099112512086540947712 (-2945964827647036057299273/641125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_6 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3994500640652193985127896616893444387150744392370601974898833965240352288657195766877013626219204375640591024767408129136881392672255373463214629948162556524336068643192620513967188029287123241681040854760661754350246853527545842963891678356676738 (-1179858448632819481446807/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_7 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3994436408919414820621462537850614295727402064102187597858107318420466066972511312381068565494119821498203379106295299997690552466003631627833889686048858857303544675419816234583862840106029936385135897776384461899819434321348941665423951577354504 (-2359678948394681360266807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_8 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3994314405092838303419028250236823224726825129391098721249829916977957386610779953673685743360872079621097640132191822620738454154164064921069961200269086541737863591492323384031690256310393932505223389846239332103706530500138632476860753805217920 (-1179803441295527972286459/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_9 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3990807784862153897451162736514031165069235085437468230480276185392486389306722082020054674509027242955059673770035812001290768252815398586510464672272508755614947452754329497538148355883274288676283284706179203744371393744455649527276352089174144 (-11787676926678765648113057/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_10 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3994282888305870525154346056547638897575649516577666728278445628037581069599775402272821627668904005886828541260805345851359449892634816525895299019069756164365793417837438247750398259993040802896182921336388226999504425021119661297720529491632256 (-11797941306300738822059577/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_11 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3993122054715128027902862817954703619158895049309482403740009520791181479270445370183071337481494583600319978245988775885787935537010659831276948229581033700384624772151167143170246620542214677669542757011021644675693285315475917795436104122105984 (-471780496760896506097083/102580000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0700_12 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3993942064208783925165262192336584359430094799432435859580385649433004045708317597401658048770711002175620023861085457403832237826078521957283158017679410979455972116324071407159815637114228315983382047111228866000048577569814548149429397753041163 (-5898467201591927316519663/1282250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0700 : ChartTree 68 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0700_0)
                (.split 0 true
                  (.leaf leaf_relativeHlawka330Band3Box0700_1)
                  (.leaf leaf_relativeHlawka330Band3Box0700_2)))
              (.leaf leaf_relativeHlawka330Band3Box0700_3))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0700_4)
              (.leaf leaf_relativeHlawka330Band3Box0700_5)))
          (.leaf leaf_relativeHlawka330Band3Box0700_6))
        (.leaf leaf_relativeHlawka330Band3Box0700_7))
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0700_8)
            (.leaf leaf_relativeHlawka330Band3Box0700_9))
          (.leaf leaf_relativeHlawka330Band3Box0700_10))
        (.leaf leaf_relativeHlawka330Band3Box0700_11)))
    (.leaf leaf_relativeHlawka330Band3Box0700_12)

private def supportIndex_relativeHlawka330Band3Box0700 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0700_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0700.support (supportIndex_relativeHlawka330Band3Box0700 0 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0700_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band3Box0700.support (supportIndex_relativeHlawka330Band3Box0700 64 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0700 : ∀ j, ((model_relativeHlawka330Band3Box0700.support j).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0700 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0700_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0700 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0700_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0700_0_valid : leaf_relativeHlawka330Band3Box0700_0.Valid model_relativeHlawka330Band3Box0700 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0700_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_1_valid : leaf_relativeHlawka330Band3Box0700_1.Valid model_relativeHlawka330Band3Box0700 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0700_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_2_valid : leaf_relativeHlawka330Band3Box0700_2.Valid model_relativeHlawka330Band3Box0700 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0700_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_3_valid : leaf_relativeHlawka330Band3Box0700_3.Valid model_relativeHlawka330Band3Box0700 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0700_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_4_valid : leaf_relativeHlawka330Band3Box0700_4.Valid model_relativeHlawka330Band3Box0700 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0700_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_5_valid : leaf_relativeHlawka330Band3Box0700_5.Valid model_relativeHlawka330Band3Box0700 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0700_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_6_valid : leaf_relativeHlawka330Band3Box0700_6.Valid model_relativeHlawka330Band3Box0700 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0700_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_7_valid : leaf_relativeHlawka330Band3Box0700_7.Valid model_relativeHlawka330Band3Box0700 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0700_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_8_valid : leaf_relativeHlawka330Band3Box0700_8.Valid model_relativeHlawka330Band3Box0700 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0700_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_9_valid : leaf_relativeHlawka330Band3Box0700_9.Valid model_relativeHlawka330Band3Box0700 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0700_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_10_valid : leaf_relativeHlawka330Band3Box0700_10.Valid model_relativeHlawka330Band3Box0700 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0700_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_11_valid : leaf_relativeHlawka330Band3Box0700_11.Valid model_relativeHlawka330Band3Box0700 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0700_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0700_12_valid : leaf_relativeHlawka330Band3Box0700_12.Valid model_relativeHlawka330Band3Box0700 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0700) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0700_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0700 : tree_relativeHlawka330Band3Box0700.Valid model_relativeHlawka330Band3Box0700 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0700_0_valid,⟨leaf_relativeHlawka330Band3Box0700_1_valid,leaf_relativeHlawka330Band3Box0700_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0700_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0700_4_valid,leaf_relativeHlawka330Band3Box0700_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0700_6_valid⟩,leaf_relativeHlawka330Band3Box0700_7_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0700_8_valid,leaf_relativeHlawka330Band3Box0700_9_valid⟩,leaf_relativeHlawka330Band3Box0700_10_valid⟩,leaf_relativeHlawka330Band3Box0700_11_valid⟩⟩,leaf_relativeHlawka330Band3Box0700_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0700 (p : ℝ) (hpa : (223/64 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0700.orders model_relativeHlawka330Band3Box0700.signs := by
    simpa only [model_relativeHlawka330Band3Box0700,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0700.orders model_relativeHlawka330Band3Box0700.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0700.orders model_relativeHlawka330Band3Box0700.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0700.caps j).Valid (223/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0700_0_valid
    · exact cap_relativeHlawka330Band3Box0700_1_valid
    · exact cap_relativeHlawka330Band3Box0700_2_valid
    · exact cap_relativeHlawka330Band3Box0700_3_valid
    · exact cap_relativeHlawka330Band3Box0700_4_valid
    · exact cap_relativeHlawka330Band3Box0700_5_valid
    · exact cap_relativeHlawka330Band3Box0700_6_valid
    · exact cap_relativeHlawka330Band3Box0700_7_valid
    · exact cap_relativeHlawka330Band3Box0700_8_valid
    · exact cap_relativeHlawka330Band3Box0700_9_valid
    · exact cap_relativeHlawka330Band3Box0700_10_valid
    · exact cap_relativeHlawka330Band3Box0700_11_valid
  have hExtra : model_relativeHlawka330Band3Box0700.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0700.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0700,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0700.signs i (model_relativeHlawka330Band3Box0700.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0700 p (223/64 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n128,support_relativeHlawka330Band3Box0700,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0700 valid_relativeHlawka330Band3Box0700
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (223/64 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0700 p ha hb X h he ht

#print axioms solution
