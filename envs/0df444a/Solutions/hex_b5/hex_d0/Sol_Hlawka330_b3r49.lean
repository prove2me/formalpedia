-- Prove2me | solution 1 for Hlawka330.b3r49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:18:45.643131+00:00
-- url     : https://prove2.me/submissions/75099505-5252-4a0a-bd63-9cbd4033c8b4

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

def gridExponentsRelative279d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219749956070, 10219749956073), (10440863269732, 10440863269735), (10663327549690, 10663327549693),
  (10887130701116, 10887130701119), (11112260914282, 11112260914285), (11338706653794, 11338706653797), (11566456648382, 11566456648385),
  (11795499881202, 11795499881205), (12025825580632, 12025825580635), (12257423211518, 12257423211521), (12490282466848, 12490282466851),
  (12724393259829, 12724393259832), (12959745716335, 12959745716338), (13196330167715, 13196330167718), (13434137143927, 13434137143930),
  (13673157366994, 13673157366997), (13913381744745, 13913381744748), (14154801364845, 14154801364848), (14397407489078, 14397407489081),
  (14641191547887, 14641191547890), (14886145135141, 14886145135144), (15132260003131, 15132260003134), (15379528057771, 15379528057774),
  (15627941353998, 15627941354001), (15877492091364, 15877492091367), (16128172609805, 16128172609808), (16379975385578, 16379975385581),
  (16632893027358, 16632893027361), (16886918272494, 16886918272497), (17142043983407, 17142043983410), (17398263144119, 17398263144122),
  (17655568856927, 17655568856930), (17913954339194, 17913954339197), (18173412920256, 18173412920259), (18433938038454, 18433938038457),
  (18695523238261, 18695523238264), (18958162167523, 18958162167526), (19221848574795, 19221848574798), (19486576306766, 19486576306769),
  (19752339305784, 19752339305787), (20019131607459, 20019131607462), (20286947338350, 20286947338353), (20555780713734, 20555780713737),
  (20825626035446, 20825626035449), (21096477689794, 21096477689797), (21368330145539, 21368330145542), (21641177951948, 21641177951951),
  (21915015736903, 21915015736906), (22189838205075, 22189838205078), (22465640136156, 22465640136159), (22742416383147, 22742416383150),
  (23020161870694, 23020161870697), (23298871593487, 23298871593490), (23578540614697, 23578540614700), (23859164064471, 23859164064474),
  (24140737138459, 24140737138462), (24423255096403, 24423255096406), (24706713260749, 24706713260752), (24991107015318, 24991107015321),
  (25276431804003, 25276431804006), (25562683129506, 25562683129509), (25849856552121, 25849856552124), (26137947688537, 26137947688540),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative279d80n64[i.val]!⟩

theorem supportGridValidRelative279d80n64 : supportGridRelative279d80n64.Valid (279/199:ℚ) (279/199:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0490_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_0_valid : cap_relativeHlawka330Band3Box0490_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_1_valid : cap_relativeHlawka330Band3Box0490_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_2_valid : cap_relativeHlawka330Band3Box0490_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_2) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_3_valid : cap_relativeHlawka330Band3Box0490_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_3) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(30103/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_4_valid : cap_relativeHlawka330Band3Box0490_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_4) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(40884913/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1997490300527/2000000000000:ℚ),(103407/10000000:ℚ),(152273/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_5_valid : cap_relativeHlawka330Band3Box0490_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_5) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(14881593069/5000000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(14881593069/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1992577740527/2000000000000:ℚ),(293031/12500000:ℚ),(15203/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_6_valid : cap_relativeHlawka330Band3Box0490_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_6) (p:=(139/40:ℚ)) (caps:=![⟨(14881593069/5000000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(14881593069/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_7_valid : cap_relativeHlawka330Band3Box0490_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_7) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_8_valid : cap_relativeHlawka330Band3Box0490_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_8) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0490_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0490_9_valid : cap_relativeHlawka330Band3Box0490_9.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0490_9) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0490 : ChartReplay 64 121 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 1857603591583316656048520755433016163894526063916376083880483850348641221914659224938585781354390559631687879321740180986461383637889394613385792809604416840281119202172261027739259754262071672328100419176695330904561258143389734680656429683700300831551663720758170636738011463377797826986617459196537884409156074205761478153192690840722933820009849054522949977262584835250810659670403834516536232068337106818581280186610318057780557645191170120405771003923907647543176978298955255712135783981264834062104775001806815892373785218041891556287818970531594614967350557002168188672448460506636488164160897987949957520090496452984254086092466748673918736112792115622104247813447079642967087102869553173174495456872732140080161906872081553430426077813253823475770307072625046587503157134882557335932440512336890301275474897640520162816554119025993399879159346921375336626134534738153661095531908393267533873520909733694614896016366058171243647347520519520278009974092895803413429487864932598785096996944431719075213965398750236578932403725154548400975856273446902713605179606101612690267299731808032164716985508238848827433048017671619213334037217297459569212851056934042943120751131732836507124112354492607759938126185781616435767801695488305625900068243824616128264750624984165909859700762743488355729354900850655041007568432052398403496143854311615822865736817839131591988639615999530042838835300453541205355197948542968987929401097692690594533237416272670436320152893583230787177360933529460350307699094679727937678957091858677467492526701117965683681835674844433515971789264244430802915416801016305694063485542645135873021591542310299056540240560228202096675966455210070494339963962449509066592162100987063289716423354049471857192434737360067501668351893405908025053124529154653540647254308368313322479592939268158506531569085101568254129215567508228331047489049730878353769408247175769800744637245455334640636569301419339477997943218058986632590912766992319543752270911691808647736392516396466299787524755448978522421381209287303854151662079654733399298036309318228182633615622446127673836486994585630221043696187502562256856841688589614658686331952272245986677962972911520911305247565848372144431025513446351630131229706857808741584536381345939003823452961127427746756743034798374952304832813295485646313493995306589988421374721417788603848038121211875788414301814810742268154143142823213995597605735727519840059296757809378435106759470833290340362039513854490087560783915222987084908688512557778945769330756187161072413029229847806990784693541188593330454328551601541723929389339656719904889023575502331545842239295016052644234079345428178157938915231645408685668552136649209896011650165085787309747642868483793801148175710401992385358584899668141156845740425000932199315894850865716719370961825437963125621771503107499507948373000955527186526325971995604013923162543386246030573564700510644551460283342684436075885892842053672043196922589168100892282616540180581544567305564640315238162246906069541754526357869703062697758910441365946320987146446681568849831821949341750245945626116970367173934292405180010874430942354209940491067 j.val
  caps := ![cap_relativeHlawka330Band3Box0490_0,cap_relativeHlawka330Band3Box0490_1,cap_relativeHlawka330Band3Box0490_2,cap_relativeHlawka330Band3Box0490_3,cap_relativeHlawka330Band3Box0490_4,cap_relativeHlawka330Band3Box0490_5,cap_relativeHlawka330Band3Box0490_6,cap_relativeHlawka330Band3Box0490_7,cap_relativeHlawka330Band3Box0490_8,cap_relativeHlawka330Band3Box0490_9]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0490_0 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976772734498991373132394141177967645800707207401827606112184937699522544984093766831594924909200886536356008945886452041832281198039451343092076039007464273678776427786050066735733114149425729417563623864092708752893334472530517952485653430771968 (-228801114003744057244103/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_1 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3974947469735715317838138553832050148941784472320863422557840544166607766014959470550671110238699575067987348222563947494827067257462149304644539833624964463053113204706300364665611040007034538298717550660532310438029056374610939917242852894679296 (-457392191920801569733669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_2 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976974259607066338882312698338690781278592439714700327283535936773651519471288298203228980782994095694719909975122615690546820564509426128034290733093779074515216180830382870696070664600087186088970153044986678251093261105516745648891058521219331 (-18305016546476389023/3996250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_3 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3977099232783819772143195707175466912238360667248477136135871934548308941845029357907602315669057898418526618199363713989203918901699644549771976317617273920997913557727131076201953713130295273640424025749769594294936769803050721048818237482574083 (-146444736391613833794303/31970000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_4 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3975811811106577870907255037045562129128132288073867511077337685816052899471607799911612477156786510374858945236073918206830936713705777556106348312020421624429722864352859411831995187125651747435218985277460394796597168194496218565431624640078083 (-731986637589528602946503/159850000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_5 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3977078681754962047869760118714102463283875633062242920984969607574481511102199322307043915400294079111187909167819684013584421744069454859281573893703071284467369986259883563289038535035659656244723302672841658146652946972557135470198409072845059 (-366109941458941792110003/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_6 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3974764307714262016683267755712945989193259677216627001480158353740913520446763856548338850240196486435685766890901253424917499308932181272783160696514365196016660319229012787309217281535144234973901296793625838758315349068569532910681533325369474 (-14292847350266230653733/3122070312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_7 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976470329625687693306214347755771032722793229003266678045688425528814089763656509274116281626089391923492068425881454761876388181648424729523337944832878165392894163852549709650398510380019504861477657343465104673787477130532654051943933334364419 (-3660539414511215616793559/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_8 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976146696503310007385821729862668534296728135283595342493812636621651985161449559844471557442527876026177391976919550285192358893060207594810547585834541995670872962447653213810976729558124631663509721334151219206966472534035631663662428428280067 (-1830120761693193423240309/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_9 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3974347660999932637151461932312775856265342137118437316408319898588782710904513326562550241219497358496882181901735553090972239285834384535845720552040235503670995802685250251499891898543160645461696082328362325172868940242827130363042303837888642 (-3658585419723571734725763/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_10 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3975617917749396145660768290049454818820774609550602663034296308984449210413401055439168046473971535318560152996417903385608636384215406562129683446682355678036080073047670398967685874821538839787366172809539462286631558355485720576153620360474752 (-365975472010149057660003/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_11 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3975607655258433452454132420308571843598154664768597717520180538855344114743637617343928401734747772590909665304049155302564856377992884436115600783074731134025144833653525510644705297947130110386657890334352012550878212870117023373757879866056832 (-228734084545154607587147/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_12 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976624709787967431411593274030979392200617449041059148997397032184007715961992980494123778164699975026738416094104799950272937696417563161964454373885260175583889136993341490393515758963734816074596614482837346524253120914744870338051853724696704 (-114396297261956319845489/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_13 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3977078629661098928175607639714176560027971990602351365071045354201503972462459466114138971917899045141675245186763425744712212942415603033247724371894316029203562939826101280186387969245190936610452604154878236314468004175027770858635666310930691 (-1830549683689250346272161/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_14 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3977078629661098926087596241716249047352807804500378405884340190856960415677712866761453913970403623528445983848532788805093648197369114748618387155209659585113920316062737798306701618569370702130644888072302653313881797919280268761895717339504899 (-114409356225730561385761/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_15 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3974953694952314763398735788128877407966601631568755529833767946083367429221279191863928095970121811416773577202564673075664679135451456458312184800439881380251309414239194008886804468972430501458904822739581975469987060171722512442889625886544002 (-114348227178129065829511/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_16 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976146774644104009724924659189912714479371501986805370205319636271418186243700125355433686362066172367197659150297815376672177520823527354619089453023964539006156661007779707336176539267544129411355277886253721571534866625902835630689356112044291 (-457530199065579297433669/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_17 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976146670456379232167046284512829639411202045897227377340901388381493393685294770870029396496905646775021855397194271796866651621771443092541003854225966635384441680515569213809308611310375632360459757410333667844716691206026069477457439661596931 (-3660241442958921139456411/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_18 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3974694892642139211228099698727590229892792572383391223335849811018987016613550342263223585743496642160044530185362694559903139058259252408936519644999782452487624042589803216218090585835181929886494915130989633255524230810693795904039779571576962 (-3658905055396227192618589/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_19 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3975636489211469660590711055189527051827547083518852223448961226251650301431120682805046546836094949678901060215577802050900522172155588400309615171219739421381989917614892896663393331884598485280554005345641437900928635437682405122189640006279296 (-36597718925152776873/7992500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_20 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3975817150727510046478536946517868258082907316828778318445330836614144131297237556579661835283453346308712205906529663439082022396994155130648172448754861584680654615408908591552728000599457471322502546477084815740580802883369542322030950871908480 (-457492265752158260828831/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0490_21 : ReplayLeaf 121 10 := (decodeReplayLeaf 16 3976712279571261410777613625435586147052469466929669658293696617660750586580949173737732814109555626108972929679739728384360339492706240910268825146558874264436228316865745156656737873773242236434987296258749060793445011267230924161420328269250688 (-3660762130903569372212941/799250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0490 : ChartTree 121 10 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0490_0)
      (.leaf leaf_relativeHlawka330Band3Box0490_1))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0490_2)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0490_3)
                  (.leaf leaf_relativeHlawka330Band3Box0490_4)))
              (.leaf leaf_relativeHlawka330Band3Box0490_5))
            (.leaf leaf_relativeHlawka330Band3Box0490_6))
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0490_7)
              (.leaf leaf_relativeHlawka330Band3Box0490_8))
            (.leaf leaf_relativeHlawka330Band3Box0490_9)))
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0490_10)
            (.leaf leaf_relativeHlawka330Band3Box0490_11))
          (.leaf leaf_relativeHlawka330Band3Box0490_12)))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0490_13)
              (.leaf leaf_relativeHlawka330Band3Box0490_14))
            (.leaf leaf_relativeHlawka330Band3Box0490_15))
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0490_16)
              (.leaf leaf_relativeHlawka330Band3Box0490_17))
            (.leaf leaf_relativeHlawka330Band3Box0490_18)))
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0490_19)
            (.leaf leaf_relativeHlawka330Band3Box0490_20))
          (.leaf leaf_relativeHlawka330Band3Box0490_21))))

private def supportIndex_relativeHlawka330Band3Box0490 {n : ℕ} (start : ℕ) (h : start+n≤121)
    (j : Fin n) : Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0490_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0490.support (supportIndex_relativeHlawka330Band3Box0490 0 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0490_through121 : ∀ j : Fin 57, ((model_relativeHlawka330Band3Box0490.support (supportIndex_relativeHlawka330Band3Box0490 64 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0490 : ∀ j, ((model_relativeHlawka330Band3Box0490.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0490 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0490_through64 a
    rwa [hEq] at hValid
  by_cases ht121 : j.val<121
  · let a : Fin 57 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0490 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0490_through121 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0490_0_valid : leaf_relativeHlawka330Band3Box0490_0.Valid model_relativeHlawka330Band3Box0490 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0490_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_1_valid : leaf_relativeHlawka330Band3Box0490_1.Valid model_relativeHlawka330Band3Box0490 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0490_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_2_valid : leaf_relativeHlawka330Band3Box0490_2.Valid model_relativeHlawka330Band3Box0490 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0490_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_3_valid : leaf_relativeHlawka330Band3Box0490_3.Valid model_relativeHlawka330Band3Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0490_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_4_valid : leaf_relativeHlawka330Band3Box0490_4.Valid model_relativeHlawka330Band3Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0490_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_5_valid : leaf_relativeHlawka330Band3Box0490_5.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0490_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_6_valid : leaf_relativeHlawka330Band3Box0490_6.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0490_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_7_valid : leaf_relativeHlawka330Band3Box0490_7.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0490_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_8_valid : leaf_relativeHlawka330Band3Box0490_8.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0490_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_9_valid : leaf_relativeHlawka330Band3Box0490_9.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0490_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_10_valid : leaf_relativeHlawka330Band3Box0490_10.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0490_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_11_valid : leaf_relativeHlawka330Band3Box0490_11.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0490_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_12_valid : leaf_relativeHlawka330Band3Box0490_12.Valid model_relativeHlawka330Band3Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0490_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_13_valid : leaf_relativeHlawka330Band3Box0490_13.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0490_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_14_valid : leaf_relativeHlawka330Band3Box0490_14.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0490_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_15_valid : leaf_relativeHlawka330Band3Box0490_15.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0490_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_16_valid : leaf_relativeHlawka330Band3Box0490_16.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0490_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_17_valid : leaf_relativeHlawka330Band3Box0490_17.Valid model_relativeHlawka330Band3Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0490_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_18_valid : leaf_relativeHlawka330Band3Box0490_18.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0490_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_19_valid : leaf_relativeHlawka330Band3Box0490_19.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0490_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_20_valid : leaf_relativeHlawka330Band3Box0490_20.Valid model_relativeHlawka330Band3Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0490_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0490_21_valid : leaf_relativeHlawka330Band3Box0490_21.Valid model_relativeHlawka330Band3Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0490_21 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0490 : tree_relativeHlawka330Band3Box0490.Valid model_relativeHlawka330Band3Box0490 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0490_0_valid,leaf_relativeHlawka330Band3Box0490_1_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0490_2_valid,⟨leaf_relativeHlawka330Band3Box0490_3_valid,leaf_relativeHlawka330Band3Box0490_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0490_5_valid⟩,leaf_relativeHlawka330Band3Box0490_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0490_7_valid,leaf_relativeHlawka330Band3Box0490_8_valid⟩,leaf_relativeHlawka330Band3Box0490_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0490_10_valid,leaf_relativeHlawka330Band3Box0490_11_valid⟩,leaf_relativeHlawka330Band3Box0490_12_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0490_13_valid,leaf_relativeHlawka330Band3Box0490_14_valid⟩,leaf_relativeHlawka330Band3Box0490_15_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0490_16_valid,leaf_relativeHlawka330Band3Box0490_17_valid⟩,leaf_relativeHlawka330Band3Box0490_18_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0490_19_valid,leaf_relativeHlawka330Band3Box0490_20_valid⟩,leaf_relativeHlawka330Band3Box0490_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0490 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0490.orders model_relativeHlawka330Band3Box0490.signs := by
    simpa only [model_relativeHlawka330Band3Box0490,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0490.orders model_relativeHlawka330Band3Box0490.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0490.orders model_relativeHlawka330Band3Box0490.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0490.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0490_0_valid
    · exact cap_relativeHlawka330Band3Box0490_1_valid
    · exact cap_relativeHlawka330Band3Box0490_2_valid
    · exact cap_relativeHlawka330Band3Box0490_3_valid
    · exact cap_relativeHlawka330Band3Box0490_4_valid
    · exact cap_relativeHlawka330Band3Box0490_5_valid
    · exact cap_relativeHlawka330Band3Box0490_6_valid
    · exact cap_relativeHlawka330Band3Box0490_7_valid
    · exact cap_relativeHlawka330Band3Box0490_8_valid
    · exact cap_relativeHlawka330Band3Box0490_9_valid
  have hExtra : model_relativeHlawka330Band3Box0490.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0490.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0490,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0490.signs i (model_relativeHlawka330Band3Box0490.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0490 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0490,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0490 valid_relativeHlawka330Band3Box0490
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0490 p ha hb X h he ht

#print axioms solution
