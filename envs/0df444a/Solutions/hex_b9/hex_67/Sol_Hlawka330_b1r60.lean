-- Prove2me | solution 1 for Hlawka330.b1r60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:54:05.843631+00:00
-- url     : https://prove2.me/submissions/e2fe0fe5-d022-42e2-b360-a52af597c825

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

def gridExponentsRelative541d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111115102268, 10111115102271), (10222592521713, 10222592521716), (10334430639051, 10334430639054),
  (10446627854559, 10446627854562), (10559182587697, 10559182587700), (10672093276729, 10672093276732), (10785358378367, 10785358378370),
  (10898976367410, 10898976367413), (11012945736410, 11012945736413), (11127264995328, 11127264995331), (11241932671213, 11241932671216),
  (11356947307883, 11356947307886), (11472307465618, 11472307465621), (11588011720853, 11588011720856), (11704058665888, 11704058665891),
  (11820446908601, 11820446908604), (11937175072167, 11937175072170), (12054241794788, 12054241794791), (12171645729423, 12171645729426),
  (12289385543533, 12289385543536), (12407459918824, 12407459918827), (12525867551004, 12525867551007), (12644607149536, 12644607149539),
  (12763677437411, 12763677437414), (12883077150908, 12883077150911), (13002805039380, 13002805039383), (13122859865026, 13122859865029),
  (13243240402681, 13243240402684), (13363945439607, 13363945439610), (13484973775287, 13484973775290), (13606324221227, 13606324221230),
  (13727995600757, 13727995600760), (13849986748845, 13849986748848), (13972296511907, 13972296511910), (14094923747624, 14094923747627),
  (14217867324766, 14217867324769), (14341126123016, 14341126123019), (14464699032798, 14464699032801), (14588584955113, 14588584955116),
  (14712782801370, 14712782801373), (14837291493233, 14837291493236), (14962109962458, 14962109962461), (15087237150744, 15087237150747),
  (15212672009579, 15212672009582), (15338413500096, 15338413500099), (15464460592928, 15464460592931), (15590812268067, 15590812268070),
  (15717467514726, 15717467514729), (15844425331202, 15844425331205), (15971684724745, 15971684724748), (16099244711431, 16099244711434),
  (16227104316027, 16227104316030), (16355262571874, 16355262571877), (16483718520761, 16483718520764), (16612471212803, 16612471212806),
  (16741519706330, 16741519706333), (16870863067765, 16870863067768), (17000500371514, 17000500371517), (17130430699856, 17130430699859),
  (17260653142832, 17260653142835), (17391166798139, 17391166798142), (17521970771028, 17521970771031), (17653064174197, 17653064174200),
  (17784446127693, 17784446127696), (17916115758813, 17916115758816), (18048072202006, 18048072202009), (18180314598779, 18180314598782),
  (18312842097602, 18312842097605), (18445653853817, 18445653853820), (18578749029550, 18578749029553), (18712126793617, 18712126793620),
  (18845786321443, 18845786321446), (18979726794974, 18979726794977), (19113947402593, 19113947402596), (19248447339038, 19248447339041),
  (19383225805324, 19383225805327), (19518282008656, 19518282008659), (19653615162359, 19653615162362), (19789224485800, 19789224485803),
  (19925109204305, 19925109204308), (20061268549097, 20061268549100), (20197701757213, 20197701757216), (20334408071437, 20334408071440),
  (20471386740231, 20471386740234), (20608637017661, 20608637017664), (20746158163334, 20746158163337), (20883949442328, 20883949442331),
  (21022010125129, 21022010125132), (21160339487563, 21160339487566), (21298936810734, 21298936810737), (21437801380962, 21437801380965),
  (21576932489722, 21576932489725), (21716329433582, 21716329433585), (21855991514144, 21855991514147), (21995918037985, 21995918037988),
  (22136108316601, 22136108316604), (22276561666347, 22276561666350), (22417277408387, 22417277408390), (22558254868632, 22558254868635),
  (22699493377691, 22699493377694), (22840992270817, 22840992270820), (22982750887852, 22982750887855), (23124768573178, 23124768573181),
  (23267044675667, 23267044675670), (23409578548628, 23409578548631), (23552369549759, 23552369549762), (23695417041102, 23695417041105),
  (23838720388988, 23838720388991), (23982278963997, 23982278964000), (24126092140910, 24126092140913), (24270159298660, 24270159298663),
  (24414479820290, 24414479820293), (24559053092909, 24559053092912), (24703878507649, 24703878507652), (24848955459619, 24848955459622),
  (24994283347864, 24994283347867), (25139861575327, 25139861575330), (25285689548802, 25285689548805), (25431766678897, 25431766678900),
  (25578092379995, 25578092379998), (25724666070212, 25724666070215), (25871487171360, 25871487171363), (26018555108908, 26018555108911),
  (26165869311945, 26165869311948), (26313429213142, 26313429213145), (26461234248718, 26461234248721), (26609283858399, 26609283858402),
  (26757577485389, 26757577485392)
]

def supportGridRelative541d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative541d160n128[i.val]!⟩

theorem supportGridValidRelative541d160n128 : supportGridRelative541d160n128.Valid (541/381:ℚ) (541/381:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1081/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455509155423/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (391429420499/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455509155423/2000000000000 : ℝ) ^ (1081/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455509155423/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1081/320:ℚ)) ⟨2455509155423, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13843263459111/10000000000000 : ℝ) ^ (1081/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13843263459111/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1081/320:ℚ)) ⟨13843263459111, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1081/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(555597043/452668750:ℚ),(19620218571/9053375000:ℚ),(720403/1000000:ℚ),(455509155423/2000000000000:ℚ),(391429420499/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0600_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(105317/50000000:ℚ),(105317/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_0_valid : cap_relativeHlawka330Band1Box0600_0.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_0) (p:=(1081/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(222427841/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40529/100000000:ℚ),(105317/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_1_valid : cap_relativeHlawka330Band1Box0600_1.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_1) (p:=(1081/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(213930247/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(213930247/2500000000000:ℚ),(222427841/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499893684689/500000000000:ℚ),(190369/50000000:ℚ),(210621/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_2_valid : cap_relativeHlawka330Band1Box0600_2.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_2) (p:=(1081/320:ℚ)) (caps:=![⟨(213930247/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(213930247/2500000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(222427841/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998936847153/5000000000000:ℚ),(190369/50000000:ℚ),(20263/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_3_valid : cap_relativeHlawka330Band1Box0600_3.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_3) (p:=(1081/320:ℚ)) (caps:=![⟨(213930247/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(213930247/2500000000000:ℚ),(213930247/2500000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(213930247/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312367114337/312500000000:ℚ),(76143/20000000:ℚ),(76143/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_4_valid : cap_relativeHlawka330Band1Box0600_4.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_4) (p:=(1081/320:ℚ)) (caps:=![⟨(213930247/2500000000000:ℚ),(213930247/2500000000000:ℚ)⟩,⟨(213930247/2500000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(213930247/2500000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(222427841/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(498898547189/500000000000:ℚ),(986479/50000000:ℚ),(105251/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_5_valid : cap_relativeHlawka330Band1Box0600_5.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_5) (p:=(1081/320:ℚ)) (caps:=![⟨(222427841/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(222427841/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(498898547189/500000000000:ℚ),(105251/50000000:ℚ),(986479/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_6_valid : cap_relativeHlawka330Band1Box0600_6.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_6) (p:=(1081/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2312629709/250000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(2312629709/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(272949/25000000:ℚ),(105317/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_7_valid : cap_relativeHlawka330Band1Box0600_7.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_7) (p:=(1081/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(222427841/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977970956253/10000000000000:ℚ),(986479/50000000:ℚ),(218223/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_8_valid : cap_relativeHlawka330Band1Box0600_8.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_8) (p:=(1081/320:ℚ)) (caps:=![⟨(222427841/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(222427841/250000000000:ℚ),(2312629709/250000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(2312629709/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(272949/25000000:ℚ),(272949/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_9_valid : cap_relativeHlawka330Band1Box0600_9.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_9) (p:=(1081/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2312629709/250000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(2312629709/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0600_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977970956253/10000000000000:ℚ),(218223/20000000:ℚ),(986479/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0600_10_valid : cap_relativeHlawka330Band1Box0600_10.Valid (1081/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0600_10) (p:=(1081/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2312629709/250000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(222427841/250000000000:ℚ)⟩,⟨(2312629709/250000000000:ℚ),(2312629709/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0600 : ChartReplay 128 110 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n128 (by decide) (541/381:ℚ) 1525492119586241465032074885016541618361481309515471690960325255902408469852053444868597491851885904849020935137550892064234425557592801528574040910949285050088175815879269746335017194858145404534603611174856083701725722546181233589557697985738699155886593353817564208151982460301874102389600088155174410979967317986093463414038859717505423000339959405060794995523178746429837240566612801925223251174833631863055695370885050392792624248162485010833751669674959837884885951928416874381827181841377559345646157790779235387214277929584005548525101614043322047766511760017296572268096557586241778204434292465875040793352597666979066757964284427526534628373837065121190664572168302460733809458053132785805832757419744239788878284064051510974315320385567443438884993573163240379389921406172098933648032806916893166860451593747603908965140657429809005250365786773579657792244975477266736053088077488118598403196214495420043310893319445809579385914265838917410228118857361596639232821177320685274551654958367025789704752394612618823287246700887022104004202540849432166639416737593215646489553215988711777615058313496914129601823296660102329859125309453875799312124431034294294395936328766047276963680869275184748709826629756744298430692030291721008748382062157919167128184088477775957301565831913141222204819031143676939488768318441112498588519970538252392771361782402167706529028803560334506071450909713314301161984049277201862965436602149643664192523025313013297589450021290771867037432192656621753536379979133911642135404864528299098258117062398021360956898353922685422321561206676649668002799061966870877859260543116971681092346797489563456024624688739723045158739282418918467509556984377466689973587075275025062792114045456224885023646131557876973514062915220415998321133114847608162509005606868557606458625223935799997908162434955137405759287037664070459861932034238001728187558159735070793660928723758264594470931893825777169686286672208479232846347220622721989512024930243758086555599075507134126066705904844683276862434507014095316644510368636236178016118143811379686915653241257443395763244934175381303853823775314862835484489432790959462310880465346388382754696980430986034650256781524972214024396612067919261970091538205404955472299880022813417224250422418198970148829368009515698616509699436607247437392022639749215877925609667737074339542250299309348493667169516906393595093701132390260079709367869226054292400181543721918765750902716697980494437417328072113925541681601043666679376756905170935304060919748496103897057479404122719213461139185029269334698196419271338577474884243794264110190656107558677945021148330573548195075479415805645107822677920931687748198754320394361074158050455077971578813653844870394066750490446297421430977678905790027026214365647588237999523703916062736635567361728580057590702531080676450994317761855644107180992 j.val
  caps := ![cap_relativeHlawka330Band1Box0600_0,cap_relativeHlawka330Band1Box0600_1,cap_relativeHlawka330Band1Box0600_2,cap_relativeHlawka330Band1Box0600_3,cap_relativeHlawka330Band1Box0600_4,cap_relativeHlawka330Band1Box0600_5,cap_relativeHlawka330Band1Box0600_6,cap_relativeHlawka330Band1Box0600_7,cap_relativeHlawka330Band1Box0600_8,cap_relativeHlawka330Band1Box0600_9,cap_relativeHlawka330Band1Box0600_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0600_0 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788535468466734043613116350824015972032509188239353377872227217897453716072197042786484638863591321805649033032587511372065056671820747965422655396467415621925834676448683834265299745820144281275870846172987721959630319162717390732829787200127232 (-19752250114134733576828041/4526687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_1 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788608113358348595466855797687663986773896608108409541388194533448433470329823467408920638588342290241857979722079166249319462078961061619194166831892919697932846108203552769968901817419955515513941179372913556190687278634134371515186706697126144 (-9876314448066290585921427/2263343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_2 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788927891534881290837166919225184264273855260054872589448214825799046410289751563201886270591451904791505676741527831370080291761580293529000276754768357462142692556976179724016122172846226481715242208801799856283805145122974311717647411192139905 (-19754296274525627386289757/4526687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_3 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788914581552946949734951581981303460190103718572149273633758344517998803172110174606126052594156248910699537205207265677740448950132556847860106031865324217305657557039728722508037995295089280971291497187206274828189243823168530247148276162781315 (-9877113301780599249924249/2263343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_4 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3789184297527370443989950769816100817931664409597863817716980986559538158348505770144108409084622113124138396116079535319213102565759059384952032469356239282715101040558277782177766187410680737464431072641445441915045133968137943690464314441564420 (-9877816426176913713616809/2263343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_5 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3789158302689855320111116032579208853812237651694943744910422858224300902636644920437011552628004052886899789740946353604262283389388373125298277520773785591319805103316657975792374467997838786958087017726397204944598154920914452379376441261523200 (-9877748658698053968971847/2263343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_6 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3789090163917369274467087345247671489096538417988814606892275636702581843683791008111041788617007728214017070020413244925026154549080590635516255191289117311802174401279550587897800781067429978069093440572587766675751694412759835544570891683463424 (-19755142108169317837046007/4526687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_7 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788941045235227884645503628949152066860893494005105048128551007277163679463341658080698576622882496914246200990796879418793340411887561323979198332882219550714235413598406167490695253439085909195299938928628026813570097704868580964550989892518144 (-19754364711002807712745167/4526687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_8 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788815811589160118815272607571361645460886449505427215969789936516250473068223503554190173143205174232344428857157719159820896595699310170696022950378188710689619113228239525015752554550069204828062074379385417626548021202014583137447892921987202 (-19753711729532073143059347/4526687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_9 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3789044477599731781459425081161312502047654393663824117848890698574245099912302265809656658215861261920880274130353722065771275547464684209886636324854114672466975040094646396414288952295101922300121188804282000180287954606639009011047528454451328 (-3950980916905786841936847/905337500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_10 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788655961571290386121722193645627975643203345466233967244508554818488684032999919985129537787221179808650504395824446290845980970738335997177315849297601018950316432027666000460943133725609714335782867395612569580857648627815728661179886960255104 (-9876439083203624412827649/2263343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_11 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788448758232174900422267391698994921879222018056645388896247949101694157442519175684792490998924655932224691675621354593900725171956045152305829835889730612674777859247382249013302003254391104449743263421296791459180199047327386636388902519500928 (-9875898916458685111277649/2263343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_12 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788393460596858983642870931635880803513182957806768385721128640244136244904235454079761399466426875652105069057591799524055615937113462709650654066840212964344962602076089705976431436640778406586114583677810983959847008303094960410250396939812992 (-19751509748128953072832611/4526687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_13 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3787629998991225201675756050999022922239633877574507572082614725329236126707578062925544623991605278749997202001001890907436233534058224875400060847605232085740409298739380539256721111887432938452737274345731553495151331291979216460794043410645257 (-3949505829362659989203097/905337500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_14 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3788555446463101600250421890317327738781771868754258367344438606201849929543256747418094731121923001783562336928554076676213337892970463426693208360564233990721420814163867333866240412061494091146544649675465533759588463822864714433061248694976775 (-3950470877130769526078097/905337500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0600_15 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3785860839318139613906276277271266938920003194380996981283502481849055810486000851204367501004751825571630201267421236121580504736302509930530844732276803721975004938123402000392868648042047895319335589430848568915471412901786043865950863527653506 (-9869152833832260522309291/2263343750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0600 : ChartTree 110 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0600_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0600_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0600_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0600_3)
                      (.leaf leaf_relativeHlawka330Band1Box0600_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0600_5))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0600_6)
              (.leaf leaf_relativeHlawka330Band1Box0600_7)))
          (.leaf leaf_relativeHlawka330Band1Box0600_8))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0600_9)
            (.leaf leaf_relativeHlawka330Band1Box0600_10))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0600_11)
            (.leaf leaf_relativeHlawka330Band1Box0600_12))))
      (.leaf leaf_relativeHlawka330Band1Box0600_13))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0600_14)
      (.leaf leaf_relativeHlawka330Band1Box0600_15))

private def supportIndex_relativeHlawka330Band1Box0600 {n : ℕ} (start : ℕ) (h : start+n≤110)
    (j : Fin n) : Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0600_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0600.support (supportIndex_relativeHlawka330Band1Box0600 0 (by decide) j)).witness).Valid supportGridRelative541d160n128 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0600_through110 : ∀ j : Fin 46, ((model_relativeHlawka330Band1Box0600.support (supportIndex_relativeHlawka330Band1Box0600 64 (by decide) j)).witness).Valid supportGridRelative541d160n128 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0600 : ∀ j, ((model_relativeHlawka330Band1Box0600.support j).witness).Valid supportGridRelative541d160n128 (541/381:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0600 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0600_through64 a
    rwa [hEq] at hValid
  by_cases ht110 : j.val<110
  · let a : Fin 46 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0600 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0600_through110 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0600_0_valid : leaf_relativeHlawka330Band1Box0600_0.Valid model_relativeHlawka330Band1Box0600 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0600_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_1_valid : leaf_relativeHlawka330Band1Box0600_1.Valid model_relativeHlawka330Band1Box0600 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0600_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_2_valid : leaf_relativeHlawka330Band1Box0600_2.Valid model_relativeHlawka330Band1Box0600 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0600_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_3_valid : leaf_relativeHlawka330Band1Box0600_3.Valid model_relativeHlawka330Band1Box0600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0600_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_4_valid : leaf_relativeHlawka330Band1Box0600_4.Valid model_relativeHlawka330Band1Box0600 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0600_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_5_valid : leaf_relativeHlawka330Band1Box0600_5.Valid model_relativeHlawka330Band1Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0600_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_6_valid : leaf_relativeHlawka330Band1Box0600_6.Valid model_relativeHlawka330Band1Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0600_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_7_valid : leaf_relativeHlawka330Band1Box0600_7.Valid model_relativeHlawka330Band1Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0600_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_8_valid : leaf_relativeHlawka330Band1Box0600_8.Valid model_relativeHlawka330Band1Box0600 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0600_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_9_valid : leaf_relativeHlawka330Band1Box0600_9.Valid model_relativeHlawka330Band1Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0600_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_10_valid : leaf_relativeHlawka330Band1Box0600_10.Valid model_relativeHlawka330Band1Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0600_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_11_valid : leaf_relativeHlawka330Band1Box0600_11.Valid model_relativeHlawka330Band1Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0600_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_12_valid : leaf_relativeHlawka330Band1Box0600_12.Valid model_relativeHlawka330Band1Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0600_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_13_valid : leaf_relativeHlawka330Band1Box0600_13.Valid model_relativeHlawka330Band1Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0600_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_14_valid : leaf_relativeHlawka330Band1Box0600_14.Valid model_relativeHlawka330Band1Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0600_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0600_15_valid : leaf_relativeHlawka330Band1Box0600_15.Valid model_relativeHlawka330Band1Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0600_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0600 : tree_relativeHlawka330Band1Box0600.Valid model_relativeHlawka330Band1Box0600 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0600_0_valid,⟨leaf_relativeHlawka330Band1Box0600_1_valid,⟨leaf_relativeHlawka330Band1Box0600_2_valid,⟨leaf_relativeHlawka330Band1Box0600_3_valid,leaf_relativeHlawka330Band1Box0600_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0600_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0600_6_valid,leaf_relativeHlawka330Band1Box0600_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0600_8_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0600_9_valid,leaf_relativeHlawka330Band1Box0600_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0600_11_valid,leaf_relativeHlawka330Band1Box0600_12_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0600_13_valid⟩,⟨leaf_relativeHlawka330Band1Box0600_14_valid,leaf_relativeHlawka330Band1Box0600_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0600 (p : ℝ) (hpa : (1081/320 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (555597043/452668750 : ℝ) (19620218571/9053375000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0600.orders model_relativeHlawka330Band1Box0600.signs := by
    simpa only [model_relativeHlawka330Band1Box0600,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0600.orders model_relativeHlawka330Band1Box0600.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0600.orders model_relativeHlawka330Band1Box0600.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0600.caps j).Valid (1081/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0600_0_valid
    · exact cap_relativeHlawka330Band1Box0600_1_valid
    · exact cap_relativeHlawka330Band1Box0600_2_valid
    · exact cap_relativeHlawka330Band1Box0600_3_valid
    · exact cap_relativeHlawka330Band1Box0600_4_valid
    · exact cap_relativeHlawka330Band1Box0600_5_valid
    · exact cap_relativeHlawka330Band1Box0600_6_valid
    · exact cap_relativeHlawka330Band1Box0600_7_valid
    · exact cap_relativeHlawka330Band1Box0600_8_valid
    · exact cap_relativeHlawka330Band1Box0600_9_valid
    · exact cap_relativeHlawka330Band1Box0600_10_valid
  have hExtra : model_relativeHlawka330Band1Box0600.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0600.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0600,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0600.signs i (model_relativeHlawka330Band1Box0600.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0600 p (1081/320 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n128,support_relativeHlawka330Band1Box0600,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0600 valid_relativeHlawka330Band1Box0600
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1081/320 : ℝ)≤p) (hb : p≤(541/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (555597043/452668750 : ℝ) (19620218571/9053375000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0600 p ha hb X h he ht

#print axioms solution
