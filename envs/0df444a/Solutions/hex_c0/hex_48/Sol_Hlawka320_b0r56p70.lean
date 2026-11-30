-- Prove2me | solution 1 for Hlawka320.b0r56p70
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:45:39.805207+00:00
-- url     : https://prove2.me/submissions/a8798d39-d7b7-4b11-b85d-71bbf7b3a171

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

def gridExponentsRelative2063d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113460734761, 10113460734764), (10227317739921, 10227317739924), (10341569335259, 10341569335262),
  (10456213860480, 10456213860483), (10571249674817, 10571249674820), (10686675156663, 10686675156666), (10802488703204, 10802488703207),
  (10918688730060, 10918688730063), (11035273670945, 11035273670948), (11152241977323, 11152241977326), (11269592118086, 11269592118089),
  (11387322579228, 11387322579231), (11505431863536, 11505431863539), (11623918490284, 11623918490287), (11742780994939, 11742780994942),
  (11862017928870, 11862017928873), (11981627859066, 11981627859069), (12101609367860, 12101609367863), (12221961052662, 12221961052665),
  (12342681525699, 12342681525702), (12463769413753, 12463769413756), (12585223357918, 12585223357921), (12707042013353, 12707042013356),
  (12829224049044, 12829224049047), (12951768147574, 12951768147577), (13074673004893, 13074673004896), (13197937330098, 13197937330101),
  (13321559845216, 13321559845219), (13445539284994, 13445539284997), (13569874396689, 13569874396692), (13694563939867, 13694563939870),
  (13819606686206, 13819606686209), (13945001419304, 13945001419307), (14070746934485, 14070746934488), (14196842038620, 14196842038623),
  (14323285549942, 14323285549945), (14450076297871, 14450076297874), (14577213122840, 14577213122843), (14704694876126, 14704694876129),
  (14832520419684, 14832520419687), (14960688625985, 14960688625988), (15089198377856, 15089198377859), (15218048568328, 15218048568331),
  (15347238100477, 15347238100480), (15476765887281, 15476765887284), (15606630851472, 15606630851475), (15736831925391, 15736831925394),
  (15867368050851, 15867368050854), (15998238178996, 15998238178999), (16129441270169, 16129441270172), (16260976293779, 16260976293782),
  (16392842228174, 16392842228177), (16525038060508, 16525038060511), (16657562786624, 16657562786627), (16790415410927, 16790415410930),
  (16923594946270, 16923594946273), (17057100413829, 17057100413832), (17190930842994, 17190930842997), (17325085271256, 17325085271259),
  (17459562744093, 17459562744096), (17594362314864, 17594362314867), (17729483044704, 17729483044707), (17864924002414, 17864924002417),
  (18000684264365, 18000684264368), (18136762914393, 18136762914396), (18273159043702, 18273159043705), (18409871750767, 18409871750770),
  (18546900141239, 18546900141242), (18684243327849, 18684243327852), (18821900430320, 18821900430323), (18959870575274, 18959870575277),
  (19098152896147, 19098152896150), (19236746533095, 19236746533098), (19375650632918, 19375650632921), (19514864348968, 19514864348971),
  (19654386841071, 19654386841074), (19794217275446, 19794217275449), (19934354824621, 19934354824624), (20074798667362, 20074798667365),
  (20215547988589, 20215547988592), (20356601979304, 20356601979307), (20497959836518, 20497959836521), (20639620763175, 20639620763178),
  (20781583968081, 20781583968084), (20923848665834, 20923848665837), (21066414076754, 21066414076757), (21209279426818, 21209279426821),
  (21352443947585, 21352443947588), (21495906876139, 21495906876142), (21639667455019, 21639667455022), (21783724932155, 21783724932158),
  (21928078560806, 21928078560809), (22072727599502, 22072727599505), (22217671311974, 22217671311977), (22362908967105, 22362908967108),
  (22508439838861, 22508439838864), (22654263206242, 22654263206245), (22800378353218, 22800378353221), (22946784568677, 22946784568680),
  (23093481146367, 23093481146370), (23240467384843, 23240467384846), (23387742587415, 23387742587418), (23535306062091, 23535306062094),
  (23683157121530, 23683157121533), (23831295082985, 23831295082988), (23979719268260, 23979719268263), (24128429003654, 24128429003657),
  (24277423619915, 24277423619918), (24426702452191, 24426702452194), (24576264839984, 24576264839987), (24726110127102, 24726110127105),
  (24876237661613, 24876237661616), (25026646795801, 25026646795804), (25177336886119, 25177336886122), (25328307293148, 25328307293151),
  (25479557381550, 25479557381553), (25631086520030, 25631086520033), (25782894081288, 25782894081291), (25934979441984, 25934979441987),
  (26087341982693, 26087341982696), (26239981087863, 26239981087866), (26392896145781, 26392896145784), (26546086548530, 26546086548533),
  (26699551691950, 26699551691953), (26853290975602, 26853290975605), (27007303802729, 27007303802732), (27161589580219, 27161589580222),
  (27316147718570, 27316147718573)
]

def supportGridRelative2063d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2063d640n128[i.val]!⟩

theorem supportGridValidRelative2063d640n128 : supportGridRelative2063d640n128.Valid (2063/1423:ℚ) (2063/1423:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1031/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2400327929543/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1662998948041/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12400327929543/10000000000000 : ℝ) ^ (1031/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12400327929543/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1031/320:ℚ)) ⟨12400327929543, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (878957929849/625000000000 : ℝ) ^ (1031/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(878957929849/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(1031/320:ℚ)) ⟨878957929849, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1031/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(60347431/51550000:ℚ),(147719409/64437500:ℚ),(709413/1000000:ℚ),(2400327929543/10000000000000:ℚ),(1662998948041/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560700_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001327/2500000000000:ℚ),(32767/50000000:ℚ),(191/62500:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_0_valid : cap_relativeHlawka320Band0BoxCap560700_0.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_0) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(1319702171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1319702171/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001327/2500000000000:ℚ),(191/62500:ℚ),(191/62500:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_1_valid : cap_relativeHlawka320Band0BoxCap560700_1.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_1) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999399833899/2000000000000:ℚ),(545667/100000000:ℚ),(305573/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_2_valid : cap_relativeHlawka320Band0BoxCap560700_2.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_2) (p:=(1031/320:ℚ)) (caps:=![⟨(1319702171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1319702171/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499249792617/2500000000000:ℚ),(545667/100000000:ℚ),(8191/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_3_valid : cap_relativeHlawka320Band0BoxCap560700_3.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_3) (p:=(1031/320:ℚ)) (caps:=![⟨(1319702171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1319702171/10000000000000:ℚ),(1319702171/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(1319702171/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996999463699/5000000000000:ℚ),(545617/100000000:ℚ),(545617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_4_valid : cap_relativeHlawka320Band0BoxCap560700_4.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_4) (p:=(1031/320:ℚ)) (caps:=![⟨(1319702171/10000000000000:ℚ),(1319702171/10000000000000:ℚ)⟩,⟨(1319702171/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(1319702171/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9972124622343/10000000000000:ℚ),(2535631/100000000:ℚ),(305341/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_5_valid : cap_relativeHlawka320Band0BoxCap560700_5.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_5) (p:=(1031/320:ℚ)) (caps:=![⟨(12312803487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001327/2500000000000:ℚ),(177577/12500000:ℚ),(191/62500:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_6_valid : cap_relativeHlawka320Band0BoxCap560700_6.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_6) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9972124622343/10000000000000:ℚ),(305341/100000000:ℚ),(2535631/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_7_valid : cap_relativeHlawka320Band0BoxCap560700_7.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_7) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001327/2500000000000:ℚ),(191/62500:ℚ),(177577/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_8_valid : cap_relativeHlawka320Band0BoxCap560700_8.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_8) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9972124620477/10000000000000:ℚ),(709709/50000000:ℚ),(2535631/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_9_valid : cap_relativeHlawka320Band0BoxCap560700_9.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_9) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(12312803487/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(177577/12500000:ℚ),(177577/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_10_valid : cap_relativeHlawka320Band0BoxCap560700_10.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_10) (p:=(1031/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560700_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9972124620477/10000000000000:ℚ),(2535631/100000000:ℚ),(709709/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560700_11_valid : cap_relativeHlawka320Band0BoxCap560700_11.Valid (1031/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560700_11) (p:=(1031/320:ℚ)) (caps:=![⟨(12312803487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12312803487/10000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(57439145411/5000000000000:ℚ),(57439145411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560700 : ChartReplay 128 98 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2063d640n128 (by decide) (2063/1423:ℚ) 68161517310374210593813637442647795515641238421179226402910546754077809976601541409852471919230741272856357298938834237461118624451854790995886747758111157822937174197052429112616671729608714006858582283996691953139134388845206728483736085052057637583200244815793455086154903488845385141399178891929651726718092552958896244707842288245953196441091244594187683549949485349634835672559920594517936299719645149488393687243803033961678181818278488080223425334789529524904933380499602833117177468800935750308148429447530789215085076712170787842809380228523881495324507815973775748670495370119139172281715673461362410476154431358531559532351539063796563733358328562065327278120747261896427588305815515616392717889958827835513838114446209355851569669476826280084732983399352934387597589799834408734623032323616907363099405355811713920022927664808476611622256152855406091400222827652892388623069255336157219660390783760998826705246604194017704043143641813258702399131011043924899368072335647230694523303127317279602030482385157737131791571396979733749829452362755538421925893876612389187436222806120263544634493803635153539558636324380685590238775770085557873236117387852543210910220788067053871592385507576562714439656603651000632973992062296518654488771104444967564132980727429166816372684105377348014716430713795611398722390017997828830612567537314299624421326941589923622537161958405799344712590662733846527731954141432581394431259109617140688568561353033435798381249541866869159378144268161470052502660385685291447736167152259976333589968823400136076004341908262418876684820794633650257516156041031906235840530449223802681441022372225025706327890866940921672971331110821459234950727345853560575991367979052516758699284716918647826911809907325741379479551244872662238087724270514310912093823120749607362900867590153846895480293842748833851393156845626607098217079035940632733262748929729134709352907690764112669626404584199829652641379383421786727711667890917447190524868868471487245889908783641918007422478904125424812305939711458493226875038978902316123492107176076478718841588880627347675928646814861938457160508787612212546840301184248629668354440563256082656364726354841349038783533139479353941968376224860997284111965795609211918543618849899101128120539628796395547400017549054873650311075306620246462493102538906684615262679507520651638524346916296121183900294218048113241465676620786118724068672615947702057573350046856634450697881904991717770222980937603613935129872342957694513003277326995141542921084351122112607906186051710190008 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560700_0,cap_relativeHlawka320Band0BoxCap560700_1,cap_relativeHlawka320Band0BoxCap560700_2,cap_relativeHlawka320Band0BoxCap560700_3,cap_relativeHlawka320Band0BoxCap560700_4,cap_relativeHlawka320Band0BoxCap560700_5,cap_relativeHlawka320Band0BoxCap560700_6,cap_relativeHlawka320Band0BoxCap560700_7,cap_relativeHlawka320Band0BoxCap560700_8,cap_relativeHlawka320Band0BoxCap560700_9,cap_relativeHlawka320Band0BoxCap560700_10,cap_relativeHlawka320Band0BoxCap560700_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560700_0 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493490858891205935045449883468476277711082753381821414993826240396663261756011575255059908560704916246620999815266956180322311803114031456891865650595728102010879771151989051844864786241855535097728430465351575578876476105291207694066195135938689 (-129638205062272477314171/32218750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_1 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493554595732288840545148701808940116020209648336004379247755966881770869518822391914325710678587958083582871360101774792477654985098653855594198590712064380077705028586015402930460899163403391033759648606291077148362986545912427613913019187761281 (-129640571175261319164171/32218750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_2 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493609476616702854172544772604464043393950789125503226648355055062401902442885970969614989714138980338571832263905175849604154457353230551052644034130550198883023216537655514351921761795490355547125154776876439812246078185134323117048129703502082 (-1037140851718325953336569/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_3 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493359868873303925511014782293151042843551832944554026721685541839235316179960210486917604858579260661701492887001167200852768016255783288614919775721730730107511471811918723267086705010174581109632267760253797346155840775799625268494071249576067 (-1037066724417061663233933/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_4 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493622395894667170622162649941421659061035796827211715727125990270212401034626141326868619921098648853707103669877896917137301705669715712672517964771163634227770732999316743139021084858421299683716493244507657363650883316156131740898221829251332 (-1037144687166626904634323/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_5 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493484789956194719235053192279687553299929093961038184084598401997087398652521075205003289667720076839984476634973481203339976631662180951738159717658433032472794953025274084798726542370467560787931298402413058294266740361668095791356846429446275 (-1037103827175740557527249/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_6 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493627605280942633885312801157808161453173685006109179611694277246606973782511572978384556622080533733035530620709067547781434270409900595940835524169998967198143701949069635134969194893931251137587138454482105536586335978169047396352607763423492 (-518573105647297857252219/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_7 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493498438548236761192011036771053888596766208258347738231488596998942416874817903171664643333108281816479035355883169868891413346494741977829581375640661622503945723519842926800172770928768134018390726600645700160625688840066494181786117761278083 (-518553939888397766291067/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_8 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493406544974333440426483117770421635829870752213928167603238465928398469053575989937924855253045935594424099664261611540117490356714918295608009256489885024377575375879849449612902791039559594973393344841198112302276111979531056386434588454805764 (-1037080606719380102850003/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_9 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493516931869515202152740939950852782606466100622512248144033980274639609399293349773453106401092088304082713176611949766872690074186868270446218932028514753811045127946244082132602624321595229066228546883209733006828617491873165074917555289055492 (-1037113374882319005252639/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_10 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3490219286169279651785638671937708703819864656039032545912617958555949663707461815897460292277856877493185420024502968772138673471862104404675762595486096154480403540439718685889576744921036530158813676532827267631539244305025583023253322327253249 (-1036134412430954458416357/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_11 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3490582875284391318742783379366481145280587173733561136199684305864181273223639957956093749431316504603133151402326150172563371574461016339815124484379570375287565324125057687358342628258777960595186793826919234721147300809624636525354003250667777 (-1036242341925019735791357/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_12 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3492882767231244492152584514560361962936472440969058418275189955975106344687086067298674510878178857761065073957270965338670361287026866566946459718957150531928978228459250530905767915992549988229431409434536841875504290142484173793387574432333954 (-1036925106435579776466357/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_13 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3490977460247843430240363717160882855342226368425994181701536978692279535962789668831744492680277637687354331070978860020984311859043406919985412664608754778384723049598511027870070628664757669755485493176189835233274308686809677941310022379495688 (-1036359478379384740954239/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_14 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3491302838514622760915058758805052871222537884992972434868957233272308294190979679665506847458165820163193384094661781062920416517287904766545637679492871976012337333483076274407667056634746507872106297442384169313875007953682131811957058103009544 (-518228041975573833120639/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_15 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3493391984739693412988592694616302077740873172660302177580671679545222794591209759353148191401173064232523126814959276365360988090450450586253591906621269485543012419922196999581104952599564299620859442041385406670646361402687751477749661947482240 (-207415258438612988714511/51550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_16 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3488925899744752558356604212902190506397517164170381772210518054885283807365269897252239162095063948200467370393780344844311535387251594502372217521286001542099441769702072239225604493269633502039964755649609762695023122692720601203963861298585728 (-129468804733757570771943/32218750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_17 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3490843969724528824156168562284763162384698860650345538217740638744602142471864589395224639810607340604188571244601185003558179300417799715684463419552522262227290234996104575382052311482345786341467779909036832133694265324964901877543948608061568 (-129539982281802980903193/32218750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_18 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3491954819253956928393696065418108148857466500418294053720146504919981744107695526846285563095963779023198125186085342526406411599905101230182808078718399368949539824410080640451468329218260128281020172024310134721949389230842400134477462563639424 (-518324821316699986119213/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560700_19 : ReplayLeaf 98 12 := (decodeReplayLeaf 16 3490728790193973685988889808636447669430328992346394821558272494848258450459898210848355619490149891619580759435293683974616997321743358747514449294462158549702016687154585463508102359959943538578476263092055685997347022614318595091879276731252864 (-518142830447283277692297/128875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560700 : ChartTree 98 12 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560700_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560700_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560700_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560700_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560700_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560700_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560700_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560700_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560700_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560700_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560700_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560700_11))
          (.leaf leaf_relativeHlawka320Band0BoxCap560700_12))
        (.leaf leaf_relativeHlawka320Band0BoxCap560700_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560700_14))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560700_15)
            (.leaf leaf_relativeHlawka320Band0BoxCap560700_16))
          (.leaf leaf_relativeHlawka320Band0BoxCap560700_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560700_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560700_19))

private def supportIndex_relativeHlawka320Band0BoxCap560700 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560700_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560700.support (supportIndex_relativeHlawka320Band0BoxCap560700 0 (by decide) j)).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560700_through98 : ∀ j : Fin 34, ((model_relativeHlawka320Band0BoxCap560700.support (supportIndex_relativeHlawka320Band0BoxCap560700 64 (by decide) j)).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560700 : ∀ j, ((model_relativeHlawka320Band0BoxCap560700.support j).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560700 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560700_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560700 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560700_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560700_0_valid : leaf_relativeHlawka320Band0BoxCap560700_0.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560700_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_1_valid : leaf_relativeHlawka320Band0BoxCap560700_1.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560700_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_2_valid : leaf_relativeHlawka320Band0BoxCap560700_2.Valid model_relativeHlawka320Band0BoxCap560700 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560700_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_3_valid : leaf_relativeHlawka320Band0BoxCap560700_3.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560700_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_4_valid : leaf_relativeHlawka320Band0BoxCap560700_4.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560700_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_5_valid : leaf_relativeHlawka320Band0BoxCap560700_5.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560700_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_6_valid : leaf_relativeHlawka320Band0BoxCap560700_6.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560700_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_7_valid : leaf_relativeHlawka320Band0BoxCap560700_7.Valid model_relativeHlawka320Band0BoxCap560700 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560700_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_8_valid : leaf_relativeHlawka320Band0BoxCap560700_8.Valid model_relativeHlawka320Band0BoxCap560700 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560700_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_9_valid : leaf_relativeHlawka320Band0BoxCap560700_9.Valid model_relativeHlawka320Band0BoxCap560700 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560700_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_10_valid : leaf_relativeHlawka320Band0BoxCap560700_10.Valid model_relativeHlawka320Band0BoxCap560700 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560700_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_11_valid : leaf_relativeHlawka320Band0BoxCap560700_11.Valid model_relativeHlawka320Band0BoxCap560700 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560700_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_12_valid : leaf_relativeHlawka320Band0BoxCap560700_12.Valid model_relativeHlawka320Band0BoxCap560700 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560700_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_13_valid : leaf_relativeHlawka320Band0BoxCap560700_13.Valid model_relativeHlawka320Band0BoxCap560700 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560700_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_14_valid : leaf_relativeHlawka320Band0BoxCap560700_14.Valid model_relativeHlawka320Band0BoxCap560700 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560700_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_15_valid : leaf_relativeHlawka320Band0BoxCap560700_15.Valid model_relativeHlawka320Band0BoxCap560700 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560700_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_16_valid : leaf_relativeHlawka320Band0BoxCap560700_16.Valid model_relativeHlawka320Band0BoxCap560700 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560700_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_17_valid : leaf_relativeHlawka320Band0BoxCap560700_17.Valid model_relativeHlawka320Band0BoxCap560700 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560700_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_18_valid : leaf_relativeHlawka320Band0BoxCap560700_18.Valid model_relativeHlawka320Band0BoxCap560700 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560700_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560700_19_valid : leaf_relativeHlawka320Band0BoxCap560700_19.Valid model_relativeHlawka320Band0BoxCap560700 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560700) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560700_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560700 : tree_relativeHlawka320Band0BoxCap560700.Valid model_relativeHlawka320Band0BoxCap560700 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560700_0_valid,leaf_relativeHlawka320Band0BoxCap560700_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560700_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560700_3_valid,leaf_relativeHlawka320Band0BoxCap560700_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560700_5_valid,leaf_relativeHlawka320Band0BoxCap560700_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560700_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560700_8_valid,leaf_relativeHlawka320Band0BoxCap560700_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560700_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_14_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560700_15_valid,leaf_relativeHlawka320Band0BoxCap560700_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560700_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560700 (p : ℝ) (hpa : (1031/320 : ℝ)≤p) (hpb : p≤(2063/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60347431/51550000 : ℝ) (147719409/64437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560700.orders model_relativeHlawka320Band0BoxCap560700.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560700,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560700.orders model_relativeHlawka320Band0BoxCap560700.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560700.orders model_relativeHlawka320Band0BoxCap560700.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560700.caps j).Valid (1031/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560700_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560700.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560700.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560700,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560700.signs i (model_relativeHlawka320Band0BoxCap560700.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560700 p (1031/320 : ℝ) (2063/640:ℚ) (2063/1423:ℚ) supportGridRelative2063d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2063d640n128,support_relativeHlawka320Band0BoxCap560700,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560700 valid_relativeHlawka320Band0BoxCap560700
private def model_relativeHlawka320Band0BoxCap560701 : ChartReplay 128 176 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2063d640n128 (by decide) (2063/1423:ℚ) 132458099629608381254326156851092115757117510723425264577638148071379902365446766436837112638072432788920264729613244642565008353122024211105955881962513079879925944940953821634750398990139033099910004316310756845640555915696299033471424745013529380096999009200278939495927300596163601822332543561944195842238591154269779619586937338992436955540077104257519775981596482092932067096864450768060023059225784725235361428286295903860549723677842408081638124949008143875098040136906982393609200419212580057984622004724646456712275103880563692804778787165718645455888384672797044550407181646655326862976587529892418774292585155818402434038384408042006421800672526160160650436013114362473097877855485390907430350543185209449666391213986864399811110780100611587891504094138389520302454957925595315942509948845432788638365682726761045922420175485802605608853412296733466777119509327266026476950727010301591296200050209910054453833735485661860751091736799788550875387859104517078704370114569391302268005474322578863039687161813293838283812283621746902596768002314900400532265759071746423546109194160414485588057626911473871997066263072106926494614419174774344923118098980899205480158253498498614414280841105101513995563656956937474769299189143260891286214002897740537414849118145027320996489573144243635141752690988321307656801912685766349446353427411490656422436702963788167223434628637167786856319277828932131717996729374805617986698790598555660317828575471957261037929341719674960604699156098885185319604096138159041895596724195360515352639679743537590569693180298860669868236674017571868168012207081741491303375265589496571175429264702681069663460060901492626353988884664939572136382534898410539725242547299980282786298775668548032624193026589245019695896996288893959772510658550064563964299230411373291153124694393399542706699247659071182684411087943188770688420431760318249361159631235197986929499617193314005073951459609954611743138815166481883910863218441145739993823331786921644137529431525656999051488738704650466827865990343331231247583133938871019822724201091566059584229113941013969074958642448939864713658233769932297584652311206896209379272985248879404926548244454666569980176373805635780387748650013036446556359107112305103497626689201105189489983495496421526484285889189562518941569653800332301826536239595810306141214664153305407415266565889430405398483191847479741443775563492835085859281353537164952536370870348015689656460507282291487067978661316249266040925217340553435996855389569495786498771838973002320239168668490704278786204801127229117220298176291812138280737470654935695875770573429783302849983476369129974273120970347054343130310547093169980039582116320582415230546555073734350294340656427774077293914856512430336261627731480211885318145231384613863153029006457085881477056929377004898466628144845806415231505315433986837705967247526209585151508889729529275283246217943696592658253356761895499728274249652656921700119880115225183908270008716446010669046409011941903692894416115653661248496323138800065352215350949466396320184078220829614180013245114724811174483026535776308409539356977482890080987771828948435764255295945228352888327117301009231484284811415716101147442619902410682581741840302983469261134046314214098850757218480970734640534311130922687325811798799571504100742994530303048308485663022060345229495290663111928448277855237580249039036011841915541665068721160944354466348967745622720207678650320026088437057481432845570237003252833144589774626860679981110729508849451288847480414300584195342319732179792281765466808496213615737839856978777608124743545576858333265126318862347207961261298143312475690385749008633305468957921642459009312982154891896319876559557071584715670593861061859469137207005498801260239341168888587400131449038138486175363929751327574143542502115246331370767496192830037996469227044840618603360051063789829635978167866358633400208413695571588274955064926977510562397051955386792985995864451128518198697770717453418157150404149698546704168438345563880546381761860856138378266697059921892901117393786632084925098106132404769074212591987376685915757083262118821404861037799266530594301649137464591052711741205727626267936015709769901814905406288881199100988863435886357736074162621075463163103228735875330871772872350765696094413393637650069869992282445954532571173655419613393877642237489266659773949815655369383416860464552497381716972786637663163314545211742266159617695862816714111021312818281941706582613825850827762509822827179997016233261615551920105249920613652204140538955497550418340574122709961 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560700_0,cap_relativeHlawka320Band0BoxCap560700_1,cap_relativeHlawka320Band0BoxCap560700_2,cap_relativeHlawka320Band0BoxCap560700_3,cap_relativeHlawka320Band0BoxCap560700_4,cap_relativeHlawka320Band0BoxCap560700_7,cap_relativeHlawka320Band0BoxCap560700_5,cap_relativeHlawka320Band0BoxCap560700_6,cap_relativeHlawka320Band0BoxCap560700_11,cap_relativeHlawka320Band0BoxCap560700_10,cap_relativeHlawka320Band0BoxCap560700_9,cap_relativeHlawka320Band0BoxCap560700_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560701_0 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493575407230460082414343820190898228499301198850784559327927772872514501109906579904181608532778750137988714433629590418224916797147831669371668398368681542698841250118931539089629483142715449908772947341093795554887655441764717240165960392732801 (-259282681313027615101671/64437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_1 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493560820948888200890203406003414913246540288574141250288624878169263850750309833496113655718037680911794765363125406665025916435117655568156218603185145031494025921561716169007475468241474625850835429988891028518766742361982425342503057291227265 (-1296408015272655783/322187500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_2 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493620963313440760246468168728091691835409161509131101085222124076874856707631722101632057333803918632472014436723953513771960428336895544333491626701567546791607018323523805720583188463601335657504998315559803673749645780314790117664342373769345 (-1037144272589627167861569/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_3 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493662508168989565743991293358850715288441258962638034450582876507510203070924039830133408339407096849385898053151554265471058410171881764694006078034372977865742106290894623914758925969548745938426278006433729067978140426902477043927890641936642 (-1037156618996330865708483/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_4 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493442385551910233679317063990788199424292746170496335529813400632397958236359693227829739431164286535412727055083637631691047618825317540294108732789895552312901463762380302478176026317243266474245321436870663268454450219915549808192529278746755 (-1037091247150057433358933/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_5 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493633882591404959580215916532298304644144831245263067989965700718469945422630376276149703500750747120846984716781678957498193829701179850375865354137801400625094039621262703788768136627336306006227106662665347581071524910888730469655915740389636 (-1037148097196220489859323/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_6 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493577490984970621680854913299809953624390435864634136831691435110447466581614703280112001598603904938982844388861467653460240951655965165952166145148271670442438197598270550102373771761824550581817566362717071123689232018318074624902126621155459 (-1037131358089766528508933/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_7 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493712987122001158508731483675869854731045880970198679163109528386248493734073009524458752930332165910340127588155297155310177440758867202530793269753701881286169020772383593346150333028793704797117932744833785696934466475452428653356786649522436 (-1037171580095098250059323/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_8 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493402663981558392603715222022772198450245368215033765715198596462778296265026580869487031739407798599793357388354636661256186540538337451854763469478143854140341496114549541182355182053784387251900163445304970935139782000645099226724356451561603 (-1037079437826943751549613/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_9 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493560195822534952860096907523442171666242226019117158219926435751074558589130350231203266412900726903080683481950820601085636727276158494576776202778339394538831200712666259323286022721112637349343196777276882901341343722768708615725849155444867 (-518563108812638438048877/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_10 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493459342104237652783338221260564986026676646851943805839975530313148407791149254631663962019869396134351918986200338826735693554884074674768175187609261818230355491514232447545000083967147724378070971162114375834439565891174757346526561861673091 (-129637032973790623836609/32218750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_11 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493540035497648137618729174702266444041404494070561579952056862097285105545155609238726826701150791942413129174611969576741245011456555282911580582612864943785325553219430798740505227357776539708566188712349391253777146036554145184347988651532548 (-1037120212493977125600003/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_12 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493647947934349008618347615548401541862774766004626975310903426885253413131170834764723198903962396177312230849789003102850165031624914265238699866787942416955856120877710504249793888109947988824535350926972245979148131902521165675284340660363524 (-64822016540918250838617/16109375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_13 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493592129360404898812041414586637739836313177428406271868411442817263895432561952764383351202120382204870063486396584230155390966608398030314068125452865191256917309333712640065529832778780208947627005757651148359066733438177450206501152426942724 (-518567841613601715071631/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_14 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3488790091044544812083479203736365328382750790652739327431534124947765291098133237132663169935812755898468521036439826971487733105690604920829930489822842954705209277687816473931653925952752570589397166020360905995737894790070649627066943777661185 (-1035710109573069840059673/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_15 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3492868936310682726634605197140198956300236349068312037635921528209183156139697463422760310954587813770106493168747128165640983725180036949363859700154222205300314101003254209873634398256462772374545719296874629028686516287565731535062428843106561 (-129615125052202330764171/32218750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_16 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3488520453210915166183630738446194286060208863881544855619576378429042193645724819558545100098950877448478984379199499179370962190554164440767212386554653667234155200179337814809684080157619797897034811282277518685534421364445513584676489027510529 (-1035630066133882416359673/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_17 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493025191852022234429339545501634934805234523348914743266889600498621328564688989634481759286455104897692393648709248404549945177009987806646988813189110239249465545527040129922358976088399817410179523836918861198880706089131137810243589198184576 (-1036967381424710078759673/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_18 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3491818463568190716240923603516105431379965119030564356767510644158679852748175015405796279884151133836204029355196053006356673976553484010835257557703012170101213941107231266492115662637898512142248186910237186506031134118727400260740068418838656 (-1036609147021885637684673/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_19 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3490340795104160137552729916492897288655064097655420911176252486401679279377787114971452649369900953519152483802724442964596208922210887831502766900168787168272356104630809958076657211618221668335232220571113600577960383357578232903264149681037440 (-518085239401431911081331/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_20 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3493071294920561630412030494121165019529088482769403885603722042390561317527271145774893950478254724444868988391504771483675635313470176656684844771154775736584645081575479373419310321910235089814016659101161456682265131474392033877900674466177281 (-1036981076670368769754239/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_21 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3492855131437052619628229615386663156460955656346151001928666573634851959173656597194519035031442041981724032969693769330501471329634806658453036083788154970690164073639482496075080853716347705822682837320104274966669271183083843153123844689355014 (-20738338161105579051/5155000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_22 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3492688222700779622730956651332555258812775857637926906272097607860774155206466095337911058532702688450704235704962767076082158856399994406772571223455273814491216585064099671540918031647410298675416018091116566611401264117801213615371651536773383 (-207373469173363411424511/51550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_23 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3492987059144483709611240398779214171419233324035545035315846575804251600451845170731558984615712917462126984916659147732560834181462668435202009417570259814624233657760998509421087973202197576035431036968748615446194526078641061037727397398847618 (-1036956075776758790179239/257750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_24 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3491510797214748759451525439308912568586207047105573190533700319923999020381161177602771074843284935064301142990432497818547206685542843994871560691262637706894445831572371173066104622323260379554836527685120083755741406826432567472256957374574722 (-64782363356584929696909/16109375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_25 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3489987155916835515836821545616596804000807626179980828880730915642009839820664228586011419178308768849288403020444323503891723911945221391735869419668488880266313310671516671361361236966152693250422070584618547102027368145070705122722148404904066 (-518032751143805860194213/128875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560701_26 : ReplayLeaf 176 12 := (decodeReplayLeaf 16 3486660311606524561197627945215480816519989306570220305374154356636594303527848116449618151367738688869972637535039189521566775552392061182016353957340939304841002588244424728962706160157475679904350967327581241626554122792178483450700127930339458 (-1035077867003229773990871/257750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560701 : ChartTree 176 12 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560701_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560701_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560701_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560701_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560701_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560701_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560701_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560701_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560701_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560701_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560701_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560701_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560701_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560701_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560701_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560701_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560701_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560701_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560701_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560701_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560701_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560701_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560701_22))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560701_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560701_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560701_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560701_26))

private def supportIndex_relativeHlawka320Band0BoxCap560701 {n : ℕ} (start : ℕ) (h : start+n≤176)
    (j : Fin n) : Fin 176 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560701_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560701.support (supportIndex_relativeHlawka320Band0BoxCap560701 0 (by decide) j)).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560701_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560701.support (supportIndex_relativeHlawka320Band0BoxCap560701 64 (by decide) j)).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560701_through176 : ∀ j : Fin 48, ((model_relativeHlawka320Band0BoxCap560701.support (supportIndex_relativeHlawka320Band0BoxCap560701 128 (by decide) j)).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560701 : ∀ j, ((model_relativeHlawka320Band0BoxCap560701.support j).witness).Valid supportGridRelative2063d640n128 (2063/1423:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560701 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560701_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560701 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560701_through128 a
    rwa [hEq] at hValid
  by_cases ht176 : j.val<176
  · let a : Fin 48 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560701 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560701_through176 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560701_0_valid : leaf_relativeHlawka320Band0BoxCap560701_0.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560701_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_1_valid : leaf_relativeHlawka320Band0BoxCap560701_1.Valid model_relativeHlawka320Band0BoxCap560701 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560701_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_2_valid : leaf_relativeHlawka320Band0BoxCap560701_2.Valid model_relativeHlawka320Band0BoxCap560701 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560701_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_3_valid : leaf_relativeHlawka320Band0BoxCap560701_3.Valid model_relativeHlawka320Band0BoxCap560701 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560701_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_4_valid : leaf_relativeHlawka320Band0BoxCap560701_4.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560701_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_5_valid : leaf_relativeHlawka320Band0BoxCap560701_5.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560701_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_6_valid : leaf_relativeHlawka320Band0BoxCap560701_6.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560701_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_7_valid : leaf_relativeHlawka320Band0BoxCap560701_7.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560701_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_8_valid : leaf_relativeHlawka320Band0BoxCap560701_8.Valid model_relativeHlawka320Band0BoxCap560701 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560701_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_9_valid : leaf_relativeHlawka320Band0BoxCap560701_9.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560701_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_10_valid : leaf_relativeHlawka320Band0BoxCap560701_10.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560701_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_11_valid : leaf_relativeHlawka320Band0BoxCap560701_11.Valid model_relativeHlawka320Band0BoxCap560701 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560701_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_12_valid : leaf_relativeHlawka320Band0BoxCap560701_12.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560701_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_13_valid : leaf_relativeHlawka320Band0BoxCap560701_13.Valid model_relativeHlawka320Band0BoxCap560701 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560701_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_14_valid : leaf_relativeHlawka320Band0BoxCap560701_14.Valid model_relativeHlawka320Band0BoxCap560701 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560701_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_15_valid : leaf_relativeHlawka320Band0BoxCap560701_15.Valid model_relativeHlawka320Band0BoxCap560701 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560701_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_16_valid : leaf_relativeHlawka320Band0BoxCap560701_16.Valid model_relativeHlawka320Band0BoxCap560701 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560701_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_17_valid : leaf_relativeHlawka320Band0BoxCap560701_17.Valid model_relativeHlawka320Band0BoxCap560701 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560701_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_18_valid : leaf_relativeHlawka320Band0BoxCap560701_18.Valid model_relativeHlawka320Band0BoxCap560701 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560701_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_19_valid : leaf_relativeHlawka320Band0BoxCap560701_19.Valid model_relativeHlawka320Band0BoxCap560701 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560701_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_20_valid : leaf_relativeHlawka320Band0BoxCap560701_20.Valid model_relativeHlawka320Band0BoxCap560701 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560701_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_21_valid : leaf_relativeHlawka320Band0BoxCap560701_21.Valid model_relativeHlawka320Band0BoxCap560701 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560701_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_22_valid : leaf_relativeHlawka320Band0BoxCap560701_22.Valid model_relativeHlawka320Band0BoxCap560701 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560701_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_23_valid : leaf_relativeHlawka320Band0BoxCap560701_23.Valid model_relativeHlawka320Band0BoxCap560701 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560701_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_24_valid : leaf_relativeHlawka320Band0BoxCap560701_24.Valid model_relativeHlawka320Band0BoxCap560701 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560701_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_25_valid : leaf_relativeHlawka320Band0BoxCap560701_25.Valid model_relativeHlawka320Band0BoxCap560701 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560701_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560701_26_valid : leaf_relativeHlawka320Band0BoxCap560701_26.Valid model_relativeHlawka320Band0BoxCap560701 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560701) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560701_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560701 : tree_relativeHlawka320Band0BoxCap560701.Valid model_relativeHlawka320Band0BoxCap560701 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560701_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560701_1_valid,leaf_relativeHlawka320Band0BoxCap560701_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560701_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560701_4_valid,leaf_relativeHlawka320Band0BoxCap560701_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560701_6_valid,leaf_relativeHlawka320Band0BoxCap560701_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560701_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560701_9_valid,leaf_relativeHlawka320Band0BoxCap560701_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560701_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560701_12_valid,leaf_relativeHlawka320Band0BoxCap560701_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560701_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560701_15_valid,leaf_relativeHlawka320Band0BoxCap560701_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560701_17_valid,leaf_relativeHlawka320Band0BoxCap560701_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560701_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560701_20_valid,leaf_relativeHlawka320Band0BoxCap560701_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560701_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560701_23_valid,leaf_relativeHlawka320Band0BoxCap560701_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560701_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560701_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560701 (p : ℝ) (hpa : (1031/320 : ℝ)≤p) (hpb : p≤(2063/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (60347431/51550000 : ℝ) (147719409/64437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560701.orders model_relativeHlawka320Band0BoxCap560701.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560701,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560701.orders model_relativeHlawka320Band0BoxCap560701.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560701.orders model_relativeHlawka320Band0BoxCap560701.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560701.caps j).Valid (1031/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560700_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560700_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560701.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560701.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560701,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560701.signs i (model_relativeHlawka320Band0BoxCap560701.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560701 p (1031/320 : ℝ) (2063/640:ℚ) (2063/1423:ℚ) supportGridRelative2063d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2063d640n128,support_relativeHlawka320Band0BoxCap560701,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560701 valid_relativeHlawka320Band0BoxCap560701
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1031/320 : ℝ)≤p) (hb : p≤(2063/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (60347431/51550000 : ℝ) (147719409/64437500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560700 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560701 p ha hb X h he ht

#print axioms solution
