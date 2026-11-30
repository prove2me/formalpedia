-- Prove2me | solution 1 for Hlawka330.b3r87
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:12:29.42783+00:00
-- url     : https://prove2.me/submissions/1061f639-6c85-4f32-a572-6c125aba841d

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

def gridExponentsRelative559d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109624503628, 10109624503631), (10219590313071, 10219590313074), (10329895853244, 10329895853247),
  (10440539568317, 10440539568320), (10551519921338, 10551519921341), (10662835393859, 10662835393862), (10774484485581, 10774484485584),
  (10886465714001, 10886465714004), (10998777614074, 10998777614077), (11111418737878, 11111418737881), (11224387654295, 11224387654298),
  (11337682948691, 11337682948694), (11451303222616, 11451303222619), (11565247093500, 11565247093503), (11679513194365, 11679513194368),
  (11794100173540, 11794100173543), (11909006694384, 11909006694387), (12024231435016, 12024231435019), (12139773088053, 12139773088056),
  (12255630360355, 12255630360358), (12371801972770, 12371801972773), (12488286659893, 12488286659896), (12605083169825, 12605083169828),
  (12722190263945, 12722190263948), (12839606716676, 12839606716679), (12957331315268, 12957331315271), (13075362859582, 13075362859585),
  (13193700161871, 13193700161874), (13312342046584, 13312342046587), (13431287350154, 13431287350157), (13550534920807, 13550534920810),
  (13670083618365, 13670083618368), (13789932314061, 13789932314064), (13910079890352, 13910079890355), (14030525240739, 14030525240742),
  (14151267269592, 14151267269595), (14272304891976, 14272304891979), (14393637033483, 14393637033486), (14515262630068, 14515262630071),
  (14637180627884, 14637180627887), (14759389983129, 14759389983132), (14881889661888, 14881889661891), (15004678639982, 15004678639985),
  (15127755902822, 15127755902825), (15251120445261, 15251120445264), (15374771271452, 15374771271455), (15498707394714, 15498707394717),
  (15622927837388, 15622927837391), (15747431630709, 15747431630712), (15872217814674, 15872217814677), (15997285437915, 15997285437918),
  (16122633557569, 16122633557572), (16248261239161, 16248261239164), (16374167556480, 16374167556483), (16500351591460, 16500351591463),
  (16626812434067, 16626812434070), (16753549182186, 16753549182189), (16880560941503, 16880560941506), (17007846825406, 17007846825409),
  (17135405954868, 17135405954871), (17263237458349, 17263237458352), (17391340471690, 17391340471693), (17519714138012, 17519714138015),
  (17648357607617, 17648357607620), (17777270037892, 17777270037895), (17906450593212, 17906450593215), (18035898444844, 18035898444847),
  (18165612770863, 18165612770866), (18295592756051, 18295592756054), (18425837591816, 18425837591819), (18556346476105, 18556346476108),
  (18687118613312, 18687118613315), (18818153214200, 18818153214203), (18949449495819, 18949449495822), (19081006681419, 19081006681422),
  (19212824000378, 19212824000381), (19344900688119, 19344900688122), (19477235986033, 19477235986036), (19609829141408, 19609829141411),
  (19742679407351, 19742679407354), (19875786042715, 19875786042718), (20009148312031, 20009148312034), (20142765485434, 20142765485437),
  (20276636838596, 20276636838599), (20410761652658, 20410761652661), (20545139214160, 20545139214163), (20679768814982, 20679768814985),
  (20814649752273, 20814649752276), (20949781328389, 20949781328392), (21085162850834, 21085162850837), (21220793632194, 21220793632197),
  (21356672990080, 21356672990083), (21492800247067, 21492800247070), (21629174730635, 21629174730638), (21765795773115, 21765795773118),
  (21902662711626, 21902662711629), (22039774888026, 22039774888029), (22177131648853, 22177131648856), (22314732345273, 22314732345276),
  (22452576333027, 22452576333030), (22590662972378, 22590662972381), (22728991628060, 22728991628063), (22867561669227, 22867561669230),
  (23006372469402, 23006372469405), (23145423406434, 23145423406437), (23284713862442, 23284713862445), (23424243223770, 23424243223773),
  (23564010880944, 23564010880947), (23704016228622, 23704016228625), (23844258665548, 23844258665551), (23984737594510, 23984737594513),
  (24125452422297, 24125452422300), (24266402559650, 24266402559653), (24407587421225, 24407587421228), (24549006425549, 24549006425552),
  (24690658994978, 24690658994981), (24832544555656, 24832544555659), (24974662537477, 24974662537480), (25117012374041, 25117012374044),
  (25259593502621, 25259593502624), (25402405364119, 25402405364122), (25545447403031, 25545447403034), (25688719067408, 25688719067411),
  (25832219808821, 25832219808824), (25975949082324, 25975949082327), (26119906346418, 26119906346421), (26264091063013, 26264091063016),
  (26408502697399, 26408502697402)
]

def supportGridRelative559d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative559d160n128[i.val]!⟩

theorem supportGridValidRelative559d160n128 : supportGridRelative559d160n128.Valid (559/399:ℚ) (559/399:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1117/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (13728888333/62500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (751151355003/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (76228888333/62500000000 : ℝ) ^ (1117/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(76228888333/62500000000:ℚ)) (y:=(2:ℚ)) (p:=(1117/320:ℚ)) ⟨76228888333, 62500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6849462421643/5000000000000 : ℝ) ^ (1117/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6849462421643/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1117/320:ℚ)) ⟨6849462421643, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1117/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(9780684923/7707300000:ℚ),(13480141587/6422750000:ℚ),(727283/1000000:ℚ),(13728888333/62500000000:ℚ),(751151355003/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0870_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(32267/20000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_0_valid : cap_relativeHlawka330Band3Box0870_0.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_0) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(80627/50000000:ℚ),(823749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_1_valid : cap_relativeHlawka330Band3Box0870_1.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_1) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(32267/20000000:ℚ),(904417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_2_valid : cap_relativeHlawka330Band3Box0870_2.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_2) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(823749/50000000:ℚ),(180793/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_3_valid : cap_relativeHlawka330Band3Box0870_3.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_3) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(904417/100000000:ℚ),(904417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_4_valid : cap_relativeHlawka330Band3Box0870_4.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_4) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(823749/50000000:ℚ),(80627/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_5_valid : cap_relativeHlawka330Band3Box0870_5.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_5) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(904417/100000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_6_valid : cap_relativeHlawka330Band3Box0870_6.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_6) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0870_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(180793/20000000:ℚ),(823749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0870_7_valid : cap_relativeHlawka330Band3Box0870_7.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0870_7) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0870 : ChartReplay 128 44 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative559d160n128 (by decide) (559/399:ℚ) 70739991085933785134941964913210136083198137898801496487622422183131685117109397533857687419476030571734191870755490363753811155696713216075844658769735100376127566736346303793175428998172736697603664714979124946460060245476459527401091431442076400852721989236882245512570156177763084322201339897210783053863199473864896994023340555135744470803919149319928766228787403861047287686100519351475585769616027359026268822308814365998690767811989000105678670764663700532859753600462346525067444790356362450658722389626018998447812666497510219585752446307284517914946213822098988553128263976705436787965179736979259129079733431506926278123997772072100551816681525564626837386816743219292407129727249379335672090730918542429104543080006691975737354113942221442253344089605981615204907547759901059670137513608669628375615686482059290726802704909908306310531792116064682254611510898775293662950905570877850786966569247543461129554710364882126957888859318559160761633571623588222880907702784685934970549391580961411655728798982108139510218863734458461892579169264842042271989885894718623677177021888854051044084742946657835251130298590185306685926828 j.val
  caps := ![cap_relativeHlawka330Band3Box0870_0,cap_relativeHlawka330Band3Box0870_1,cap_relativeHlawka330Band3Box0870_2,cap_relativeHlawka330Band3Box0870_3,cap_relativeHlawka330Band3Box0870_4,cap_relativeHlawka330Band3Box0870_5,cap_relativeHlawka330Band3Box0870_6,cap_relativeHlawka330Band3Box0870_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0870_0 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4006008331216776117479314576694768413250281914280002457022239952220226815375782920082105355797759390937338461539924669174776272249871110962690789126680886249760621869060539461003185493323707007664770112991182424302423695749850781538982182723539200 (-14817248674194271091870079/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_1 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4003287572952710198432420642289374630336577040219530735006911218112304233382015549745944748395007919796437128176245923604974775815811990193745792176866080704882441686594425317604079276987812400651421980100408672587968100353481542795360528145600768 (-59228741152708636975939599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_2 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4001923286780970089797659837457026106672504689756704624617408913861563630365289516256975049787355375136656982644750423988282587112481135762504897977396206812397993109452215989400909624939589550588897966966237962497048374032484984169443742597796096 (-59208557446912166953109283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_3 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4005706759845276372818468872139262578706655049414776653460279389282737571653381679225145149709947162695023771941588121799097375913980294792608759484867867623134080188096487147532899880146709661774646659700933220945971272848847884435824931122716802 (-59264532834224637503571033/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_4 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4005216634737528530075045401507706914630589878536131491029841116183108872612967834825560275509239383854170236116537825144321835744893519556721631220066399276277634337295872717218217908369990457958903579589171873321870251055051674492932616617218306 (-59257281640123520985939599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_5 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4005562850549410387854459930425406818331579026730419468677992351029368098455354143202754020852134541163290776933057405365079200272830404924313646726994858262269089344412145324341960500365645369627264228037522583460763901655468826716185743888503042 (-59262403761209025161078967/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_6 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4005822955206155399750146156870554408961587024172116054472563815828026054531565061084121533291944539264432128919809908422845368407201217391524013057335453931783181800062690357721618424591632499927958653655861105128438519871349404996232219911356544 (-59266252523727647687309283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_7 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4001558030662250667289081086236966694201948127454227378740218614758656732885877449175206410289282891805246324051203601039063206895665837454981551433814648431439429230639814702310546662903573393715778177575067783940731561670211305526420271759851648 (-59203153117635983234209283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_8 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4003563826706909398409493381565062682898422561496577823198499264821321509345351233336041576913506055523444968827706008424249757085030631782563479002773817118318579677155366786189453942317109513409632244349408294925971127603373647143136809658372355 (-59232827536098933314589599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_9 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4003200914812014198259719031618754082818945917697858632730693196182307614057658799848489471966002374810504420503190621816218970266567419531697417409190517490455594681397426274981063355567014945338769478494421831762844746081703732843635243284078720 (-59227459591113801271539599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0870_10 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 4005194260423474656708400510130348263250105295899193557370063926726714319353848122779957725967640581005899348091744269737082535379160298315627991289727323744635352828113099787174715587109990547843946951922153863030961922899266710566889876577779840 (-7407118858640172754780639/1605687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0870 : ChartTree 44 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0870_0)
              (.leaf leaf_relativeHlawka330Band3Box0870_1))
            (.leaf leaf_relativeHlawka330Band3Box0870_2))
          (.leaf leaf_relativeHlawka330Band3Box0870_3))
        (.leaf leaf_relativeHlawka330Band3Box0870_4))
      (.leaf leaf_relativeHlawka330Band3Box0870_5))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0870_6)
            (.leaf leaf_relativeHlawka330Band3Box0870_7))
          (.leaf leaf_relativeHlawka330Band3Box0870_8))
        (.leaf leaf_relativeHlawka330Band3Box0870_9))
      (.leaf leaf_relativeHlawka330Band3Box0870_10))

private theorem support_relativeHlawka330Band3Box0870 : ∀ j, ((model_relativeHlawka330Band3Box0870.support j).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0870_0_valid : leaf_relativeHlawka330Band3Box0870_0.Valid model_relativeHlawka330Band3Box0870 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0870_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_1_valid : leaf_relativeHlawka330Band3Box0870_1.Valid model_relativeHlawka330Band3Box0870 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0870_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_2_valid : leaf_relativeHlawka330Band3Box0870_2.Valid model_relativeHlawka330Band3Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0870_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_3_valid : leaf_relativeHlawka330Band3Box0870_3.Valid model_relativeHlawka330Band3Box0870 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0870_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_4_valid : leaf_relativeHlawka330Band3Box0870_4.Valid model_relativeHlawka330Band3Box0870 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0870_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_5_valid : leaf_relativeHlawka330Band3Box0870_5.Valid model_relativeHlawka330Band3Box0870 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0870_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_6_valid : leaf_relativeHlawka330Band3Box0870_6.Valid model_relativeHlawka330Band3Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0870_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_7_valid : leaf_relativeHlawka330Band3Box0870_7.Valid model_relativeHlawka330Band3Box0870 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0870_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_8_valid : leaf_relativeHlawka330Band3Box0870_8.Valid model_relativeHlawka330Band3Box0870 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0870_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_9_valid : leaf_relativeHlawka330Band3Box0870_9.Valid model_relativeHlawka330Band3Box0870 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0870_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0870_10_valid : leaf_relativeHlawka330Band3Box0870_10.Valid model_relativeHlawka330Band3Box0870 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0870) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0870_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0870 : tree_relativeHlawka330Band3Box0870.Valid model_relativeHlawka330Band3Box0870 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0870_0_valid,leaf_relativeHlawka330Band3Box0870_1_valid⟩,leaf_relativeHlawka330Band3Box0870_2_valid⟩,leaf_relativeHlawka330Band3Box0870_3_valid⟩,leaf_relativeHlawka330Band3Box0870_4_valid⟩,leaf_relativeHlawka330Band3Box0870_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0870_6_valid,leaf_relativeHlawka330Band3Box0870_7_valid⟩,leaf_relativeHlawka330Band3Box0870_8_valid⟩,leaf_relativeHlawka330Band3Box0870_9_valid⟩,leaf_relativeHlawka330Band3Box0870_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0870 (p : ℝ) (hpa : (1117/320 : ℝ)≤p) (hpb : p≤(559/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0870.orders model_relativeHlawka330Band3Box0870.signs := by
    simpa only [model_relativeHlawka330Band3Box0870,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0870.orders model_relativeHlawka330Band3Box0870.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0870.orders model_relativeHlawka330Band3Box0870.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0870.caps j).Valid (1117/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0870_0_valid
    · exact cap_relativeHlawka330Band3Box0870_1_valid
    · exact cap_relativeHlawka330Band3Box0870_2_valid
    · exact cap_relativeHlawka330Band3Box0870_3_valid
    · exact cap_relativeHlawka330Band3Box0870_4_valid
    · exact cap_relativeHlawka330Band3Box0870_5_valid
    · exact cap_relativeHlawka330Band3Box0870_6_valid
    · exact cap_relativeHlawka330Band3Box0870_7_valid
  have hExtra : model_relativeHlawka330Band3Box0870.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0870.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0870,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0870.signs i (model_relativeHlawka330Band3Box0870.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0870 p (1117/320 : ℝ) (559/160:ℚ) (559/399:ℚ) supportGridRelative559d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative559d160n128,support_relativeHlawka330Band3Box0870,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0870 valid_relativeHlawka330Band3Box0870
private def cap_relativeHlawka330Band3Box0871_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(28713/100000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0871_0_valid : cap_relativeHlawka330Band3Box0871_0.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0871_0) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0871_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998342217993/10000000000000:ℚ),(146979/50000000:ℚ),(10083/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0871_2_valid : cap_relativeHlawka330Band3Box0871_2.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0871_2) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0871_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9998342217593/10000000000000:ℚ),(146979/50000000:ℚ),(3589/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0871_3_valid : cap_relativeHlawka330Band3Box0871_3.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0871_3) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(626424429/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0871_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312396393427/312500000000:ℚ),(58789/20000000:ℚ),(58789/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0871_4_valid : cap_relativeHlawka330Band3Box0871_4.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0871_4) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0871 : ChartReplay 128 116 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative559d160n128 (by decide) (559/399:ℚ) 326649650249635147821087205499878512995598778027913284268450901118129653090999502998735311758956255015808568771848786477459855888151210525746037178586919622199249393068896373905679769499403089716157917234782786583706423714985802161170442349132747913429209396068699041244997723327041155237744394001734150539767333365128382403524578013942605968488312868703895979024368685077844829955057806076936841303820791400153273931946756292952860211556528670078045274111185699101309745258716980152762547430890836635829408273031834721420423983166087652359400492766596905043129090583220537764323628247839318755643367260466201745179776267789132787090255926410259634537155838685971630060760265045301512402240055984057777822453456722799130503921807728604730491793720634523328850283968331207625847509342020868090094671438936791081092714650032185801735803399441200552856207005948580100409308055024200565924770255180894367105975375553832867516096686409413186385835773209084388681515108380234078952913586432665680247769680839791850986831593798089078509112566504810060405788969015587094952548202896778713869268301047017694151765129202831957527493447959080578713427254821483191153264518799735396076958881412038384549689729991658099302205474324211533057565011172663785895288731564170452314314048373578708710816154608795073594202367213309378546497984679466495065920178181889379110763431378187261913081627180547872257613805648685061157015967916470676148854805819852005413743719941963674729066461469113446986019492546143668786108380015983000031711915744481278263988785167956381453014015234325927828875797455191488006759769854127037663953217008348639547875567876904962881366728023873149272045046114752144940515640337892036813643658802783942443032351674978780545050220814649424657819107112320818595025426704080623596356565120566010935550037270043460456386384312348158329581103368254540991672349123017782760415958258330621788028739490158773492494743206021533877626500969463415650405777106879221877581120168470502579676706543832599769680359367115887634137610475115378362632254740852760237990187777372121332175879929014579815766161088257346123707222674721644666469735586076082259695737528408005543277552922087627265848246563014709707785861692002147464983372722467432506963293952220002200463168724381200908289565254489727460154557451735159295629236820024941191931217325208819825080032870842424681098906074702657793793243666638620472907653602111515141352670345056144099329827531945688428125485855019384478143826934065917476245256976538698429020656084935629515530345389846188196023514893649819830347564822889600124778822066501602294864590605692530095967345837968859807160961428933894751658140932890393497417956603770049583999262825924191681448065477175886295215125301302302232773338477090022841313865037110135098981584148147433135435840342291317252537426675782738298420591178375294148249009426343446880438634926075773205601662206669596297751522949472603911806492770016161792153940759676579088086458521279013531233415959701840209243222084013 j.val
  caps := ![cap_relativeHlawka330Band3Box0871_0,cap_relativeHlawka330Band3Box0870_0,cap_relativeHlawka330Band3Box0871_2,cap_relativeHlawka330Band3Box0871_3,cap_relativeHlawka330Band3Box0871_4,cap_relativeHlawka330Band3Box0870_1,cap_relativeHlawka330Band3Box0870_5,cap_relativeHlawka330Band3Box0870_6,cap_relativeHlawka330Band3Box0870_3,cap_relativeHlawka330Band3Box0870_4,cap_relativeHlawka330Band3Box0870_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0871_0 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005921829357668694012048760975470192460875752871577328009172721624799635409272967586656367787200008752537151965148435961274536888336401007438653914537902463397698775776775352290039028624589053262361949671550061202814888764241229489699430155530369 (-14816929022234098859310237/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_1 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005612496000618167738684004878800008519277069930446339197574155658826943526454239595651861311641357896055476410349209120658968620386495659573518743418210660860053595825733828124071598585017506706098873567423698287473476681652261158101892761669890 (-14815784554525284113929921/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_2 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4004636908185838804689345156599821295924694672348030596636916221859101317477765776723886022756335971987140134975358689937115157266899708417764256773173867990233708563219607194194958373034016364645593087493923517642289779220584529809595655993446658 (-14812176077429088510307579/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_3 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005803576289210113513501055483019829049827887852707778315994934009714284269092982285118204315001446879086900394638575582969955140558901255044669650072277305163933982980645842716718956580359337229314228086443770299639876800250536069567863923036291 (-59265965474364534487181991/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_4 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005229501921629283373075349024063319284678611434916100325138016273384679985931182211609734222144996999529177880276893541010696756934835371812452519651974299800367355095716830517608144782045699254064942224273814277880543053446959956959870852550916 (-59257471610115113527211053/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_5 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4006029611559712747637182900534202597193219374660878641042020387465013606378281521214980506711666264895722018278507502859963953729802829316508399970673641286352770693457469874702057790362880840979807391499846792193980060401962725664665614410862852 (-59269308774750103057214109/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_6 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4002609779704380757912382626344790259432728688527598765546635431007586196071790768253464364305310327042276579035882240101308170571633110798756452107683460412828432321566508093319848060954357098300832325101941340041383772885867750428475329233572097 (-59218713756652347164159283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_7 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005518518672204661846816917087259350670980086764633868933292137880405222352787101618027021349812628894961604931336779746209001252098990216852167122553309774755941515716884696508270902967578627821544230805440904789355801702821405492552983112864001 (-59261748808716376845728967/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_8 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4002304197105448274319390307039371089909071957426550140775690468836149809702524652144330035601028676062444968853918945865354057774158686812443938278188337766047597945463023956285471013244875461848193389436036044864131651097492596931114432938135809 (-29607095718362349667859283/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_9 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005699727173804210854912240033813473021336110184639571359925378615043876816065297903788045619084818988404348498867709842193439416746278119291285386647355133599321067316244411983401026035786771644636274857506488445414106141409980626645029372182656 (-59264429075020101766521033/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_10 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005185690983051403355303620871526629406052781031665324932130812503121594121244559262795201615629034671392329489768627128330109792976781574463432085541650294496880054534913610387068263246121253556192824408037323127463344386282279596198951659069568 (-59256824113439138619689599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_11 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4003961146598156123205051639008153839041976043266353195552036615406867832809104524999695791528570972637445027929332682336697593212397031099980302380154459195439816525737418543735126805441273374272945809089702617951620818068252978250771764392251654 (-14809676810484832433620079/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_12 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005629426506013830777440843306119580068992330092980207252027330475511610055265936291826385460571362235754906331099018809730591153017596552925282639473030445808992066376489176535334972230275022336532348456095925728152601718332848247981059140243713 (-14815847196962256544592421/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_13 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005674774213543625629147043023015928747524624123779946415596306413467445811037770437419587974454383542525747322784913442363377093526831677221501604086343870741495705146631917851420231632977369842495587217111920043238941063228633628228186161828102 (-29632031182035551249799441/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_14 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4004109431778494351596803467127596132291620213508819698056375482902587537948265249523420348245842940963130655169589179306049057094596609182770556867125843880617096613213302954642215800647645081719201363323265391408525558892831933910136582768447751 (-59240900418261465406809283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_15 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005153679304386524209568949902777440278695714182686641563682679675937145321417347236395780737143032092538658733597234021614849684956638865827845745356810945442852723037731914278002912078992905987420444838948066476862553427467876848488635159064706 (-59256350302437068636139599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_16 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4001825584741369635757750707186170556276733138952561397978673754620457791180066694868804261068992897639844659409133030697531036461939568456198179343658747823279720440914905959713120209184872753885753015682788085669149611884686305025817686838816898 (-59207110784280250072339599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_17 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4005653702246058379272807154838915633462044549286560479197964224711547558606072811482117365342470858174837779870182683118781197282739571737007072600304572048116471231539068257744169185764325542065722794166480101703730119392625063267095359126777986 (-59263748109742170300771033/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_18 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4004486096453157435596161762190558355812522018017870462894714047810824422783290121148273915570417093412563150154517747058257732349737376698261555440100059095444580222503956214385866895475608515541399140664370165611594348012259495397795409291284610 (-29623236780680197765475559/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0871_19 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 4003152910317484040713094034257915596963749824550856996476055961875620152065127649810453021319015779856541618834583377215969682867328441305559683954840180668686488342963096509208351905000863220767156083525273675415505926277421562817552678172676226 (-59226749669376558901485829/12845500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0871 : ChartTree 116 11 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0871_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0871_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0871_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0871_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0871_4)
                        (.leaf leaf_relativeHlawka330Band3Box0871_5))))))
              (.leaf leaf_relativeHlawka330Band3Box0871_6))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0871_7)
              (.leaf leaf_relativeHlawka330Band3Box0871_8)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0871_9)
              (.leaf leaf_relativeHlawka330Band3Box0871_10))
            (.leaf leaf_relativeHlawka330Band3Box0871_11)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0871_12)
          (.leaf leaf_relativeHlawka330Band3Box0871_13)))
      (.leaf leaf_relativeHlawka330Band3Box0871_14))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0871_15)
            (.leaf leaf_relativeHlawka330Band3Box0871_16))
          (.leaf leaf_relativeHlawka330Band3Box0871_17))
        (.leaf leaf_relativeHlawka330Band3Box0871_18))
      (.leaf leaf_relativeHlawka330Band3Box0871_19))

private def supportIndex_relativeHlawka330Band3Box0871 {n : ℕ} (start : ℕ) (h : start+n≤116)
    (j : Fin n) : Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0871_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0871.support (supportIndex_relativeHlawka330Band3Box0871 0 (by decide) j)).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0871_through116 : ∀ j : Fin 52, ((model_relativeHlawka330Band3Box0871.support (supportIndex_relativeHlawka330Band3Box0871 64 (by decide) j)).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0871 : ∀ j, ((model_relativeHlawka330Band3Box0871.support j).witness).Valid supportGridRelative559d160n128 (559/399:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0871 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0871_through64 a
    rwa [hEq] at hValid
  by_cases ht116 : j.val<116
  · let a : Fin 52 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0871 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0871_through116 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0871_0_valid : leaf_relativeHlawka330Band3Box0871_0.Valid model_relativeHlawka330Band3Box0871 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0871_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_1_valid : leaf_relativeHlawka330Band3Box0871_1.Valid model_relativeHlawka330Band3Box0871 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0871_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_2_valid : leaf_relativeHlawka330Band3Box0871_2.Valid model_relativeHlawka330Band3Box0871 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0871_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_3_valid : leaf_relativeHlawka330Band3Box0871_3.Valid model_relativeHlawka330Band3Box0871 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0871_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_4_valid : leaf_relativeHlawka330Band3Box0871_4.Valid model_relativeHlawka330Band3Box0871 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0871_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_5_valid : leaf_relativeHlawka330Band3Box0871_5.Valid model_relativeHlawka330Band3Box0871 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0871_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_6_valid : leaf_relativeHlawka330Band3Box0871_6.Valid model_relativeHlawka330Band3Box0871 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0871_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_7_valid : leaf_relativeHlawka330Band3Box0871_7.Valid model_relativeHlawka330Band3Box0871 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0871_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_8_valid : leaf_relativeHlawka330Band3Box0871_8.Valid model_relativeHlawka330Band3Box0871 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0871_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_9_valid : leaf_relativeHlawka330Band3Box0871_9.Valid model_relativeHlawka330Band3Box0871 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0871_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_10_valid : leaf_relativeHlawka330Band3Box0871_10.Valid model_relativeHlawka330Band3Box0871 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0871_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_11_valid : leaf_relativeHlawka330Band3Box0871_11.Valid model_relativeHlawka330Band3Box0871 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0871_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_12_valid : leaf_relativeHlawka330Band3Box0871_12.Valid model_relativeHlawka330Band3Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0871_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_13_valid : leaf_relativeHlawka330Band3Box0871_13.Valid model_relativeHlawka330Band3Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0871_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_14_valid : leaf_relativeHlawka330Band3Box0871_14.Valid model_relativeHlawka330Band3Box0871 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0871_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_15_valid : leaf_relativeHlawka330Band3Box0871_15.Valid model_relativeHlawka330Band3Box0871 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0871_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_16_valid : leaf_relativeHlawka330Band3Box0871_16.Valid model_relativeHlawka330Band3Box0871 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0871_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_17_valid : leaf_relativeHlawka330Band3Box0871_17.Valid model_relativeHlawka330Band3Box0871 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0871_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_18_valid : leaf_relativeHlawka330Band3Box0871_18.Valid model_relativeHlawka330Band3Box0871 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0871_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0871_19_valid : leaf_relativeHlawka330Band3Box0871_19.Valid model_relativeHlawka330Band3Box0871 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0871) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0871_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0871 : tree_relativeHlawka330Band3Box0871.Valid model_relativeHlawka330Band3Box0871 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0871_0_valid,⟨leaf_relativeHlawka330Band3Box0871_1_valid,⟨leaf_relativeHlawka330Band3Box0871_2_valid,⟨leaf_relativeHlawka330Band3Box0871_3_valid,⟨leaf_relativeHlawka330Band3Box0871_4_valid,leaf_relativeHlawka330Band3Box0871_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0871_6_valid⟩,⟨leaf_relativeHlawka330Band3Box0871_7_valid,leaf_relativeHlawka330Band3Box0871_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0871_9_valid,leaf_relativeHlawka330Band3Box0871_10_valid⟩,leaf_relativeHlawka330Band3Box0871_11_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0871_12_valid,leaf_relativeHlawka330Band3Box0871_13_valid⟩⟩,leaf_relativeHlawka330Band3Box0871_14_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0871_15_valid,leaf_relativeHlawka330Band3Box0871_16_valid⟩,leaf_relativeHlawka330Band3Box0871_17_valid⟩,leaf_relativeHlawka330Band3Box0871_18_valid⟩,leaf_relativeHlawka330Band3Box0871_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0871 (p : ℝ) (hpa : (1117/320 : ℝ)≤p) (hpb : p≤(559/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0871.orders model_relativeHlawka330Band3Box0871.signs := by
    simpa only [model_relativeHlawka330Band3Box0871,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0871.orders model_relativeHlawka330Band3Box0871.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0871.orders model_relativeHlawka330Band3Box0871.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0871.caps j).Valid (1117/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0871_0_valid
    · exact cap_relativeHlawka330Band3Box0870_0_valid
    · exact cap_relativeHlawka330Band3Box0871_2_valid
    · exact cap_relativeHlawka330Band3Box0871_3_valid
    · exact cap_relativeHlawka330Band3Box0871_4_valid
    · exact cap_relativeHlawka330Band3Box0870_1_valid
    · exact cap_relativeHlawka330Band3Box0870_5_valid
    · exact cap_relativeHlawka330Band3Box0870_6_valid
    · exact cap_relativeHlawka330Band3Box0870_3_valid
    · exact cap_relativeHlawka330Band3Box0870_4_valid
    · exact cap_relativeHlawka330Band3Box0870_7_valid
  have hExtra : model_relativeHlawka330Band3Box0871.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0871.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0871,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0871.signs i (model_relativeHlawka330Band3Box0871.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0871 p (1117/320 : ℝ) (559/160:ℚ) (559/399:ℚ) supportGridRelative559d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative559d160n128,support_relativeHlawka330Band3Box0871,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0871 valid_relativeHlawka330Band3Box0871
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1117/320 : ℝ)≤p) (hb : p≤(559/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0870 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0871 p ha hb X h he ht

#print axioms solution
