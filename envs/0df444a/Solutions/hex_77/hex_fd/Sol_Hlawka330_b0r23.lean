-- Prove2me | solution 1 for Hlawka330.b0r23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:56:25.454137+00:00
-- url     : https://prove2.me/submissions/ea593457-3f4d-43f9-9208-cc18da94602d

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

def gridExponentsRelative53d16n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112097540340, 10112097540343), (10224571486363, 10224571486366), (10337420191945, 10337420191948),
  (10450642030698, 10450642030701), (10564235395580, 10564235395583), (10678198698519, 10678198698522), (10792530370054, 10792530370057),
  (10907228858977, 10907228858980), (11022292631987, 11022292631990), (11137720173358, 11137720173361), (11253509984606, 11253509984609),
  (11369660584175, 11369660584178), (11486170507124, 11486170507127), (11603038304822, 11603038304825), (11720262544657, 11720262544660),
  (11837841809744, 11837841809747), (11955774698646, 11955774698649), (12074059825099, 12074059825102), (12192695817746, 12192695817749),
  (12311681319877, 12311681319880), (12431014989171, 12431014989174), (12550695497451, 12550695497454), (12670721530440, 12670721530443),
  (12791091787525, 12791091787528), (12911804981526, 12911804981529), (13032859838468, 13032859838471), (13154255097365, 13154255097368),
  (13275989510000, 13275989510003), (13398061840716, 13398061840719), (13520470866213, 13520470866216), (13643215375342, 13643215375345),
  (13766294168913, 13766294168916), (13889706059499, 13889706059502), (14013449871254, 14013449871257), (14137524439721, 14137524439724),
  (14261928611658, 14261928611661), (14386661244862, 14386661244865), (14511721207994, 14511721207997), (14637107380415, 14637107380418),
  (14762818652018, 14762818652021), (14888853923065, 14888853923068), (15015212104035, 15015212104038), (15141892115466, 15141892115469),
  (15268892887804, 15268892887807), (15396213361253, 15396213361256), (15523852485636, 15523852485639), (15651809220246, 15651809220249),
  (15780082533711, 15780082533714), (15908671403856, 15908671403859), (16037574817571, 16037574817574), (16166791770676, 16166791770679),
  (16296321267801, 16296321267804), (16426162322250, 16426162322253), (16556313955884, 16556313955887), (16686775199002, 16686775199005),
  (16817545090215, 16817545090218), (16948622676336, 16948622676339), (17080007012265, 17080007012268), (17211697160876, 17211697160879),
  (17343692192907, 17343692192910), (17475991186854, 17475991186857), (17608593228866, 17608593228869), (17741497412638, 17741497412641),
  (17874702839314, 17874702839317), (18008208617382, 18008208617385), (18142013862583, 18142013862586), (18276117697808, 18276117697811),
  (18410519253008, 18410519253011), (18545217665102, 18545217665105), (18680212077880, 18680212077883), (18815501641923, 18815501641926),
  (18951085514506, 18951085514509), (19086962859520, 19086962859523), (19223132847383, 19223132847386), (19359594654955, 19359594654958),
  (19496347465463, 19496347465466), (19633390468414, 19633390468417), (19770722859520, 19770722859523), (19908343840622, 19908343840625),
  (20046252619609, 20046252619612), (20184448410345, 20184448410348), (20322930432601, 20322930432604), (20461697911974, 20461697911977),
  (20600750079821, 20600750079824), (20740086173189, 20740086173192), (20879705434747, 20879705434750), (21019607112715, 21019607112718),
  (21159790460800, 21159790460803), (21300254738132, 21300254738135), (21440999209197, 21440999209200), (21582023143776, 21582023143779),
  (21723325816882, 21723325816885), (21864906508697, 21864906508700), (22006764504516, 22006764504519), (22148899094686, 22148899094689),
  (22291309574545, 22291309574548), (22433995244368, 22433995244371), (22576955409311, 22576955409314), (22720189379353, 22720189379356),
  (22863696469243, 22863696469246), (23007475998445, 23007475998448), (23151527291088, 23151527291091), (23295849675908, 23295849675911),
  (23440442486204, 23440442486207), (23585305059784, 23585305059787), (23730436738912, 23730436738915), (23875836870266, 23875836870269),
  (24021504804884, 24021504804887), (24167439898118, 24167439898121), (24313641509590, 24313641509593), (24460109003142, 24460109003145),
  (24606841746792, 24606841746795), (24753839112691, 24753839112694), (24901100477077, 24901100477080), (25048625220231, 25048625220234),
  (25196412726437, 25196412726440), (25344462383938, 25344462383941), (25492773584892, 25492773584895), (25641345725337, 25641345725340),
  (25790178205146, 25790178205149), (25939270427990, 25939270427993), (26088621801294, 26088621801297), (26238231736206, 26238231736209),
  (26388099647552, 26388099647555), (26538224953803, 26538224953806), (26688607077034, 26688607077037), (26839245442893, 26839245442896),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative53d16n128[i.val]!⟩

theorem supportGridValidRelative53d16n128 : supportGridRelative53d16n128.Valid (53/37:ℚ) (53/37:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (529/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (583108287357/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (402261761287/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3083108287357/2500000000000 : ℝ) ^ (529/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3083108287357/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(529/160:ℚ)) ⟨3083108287357, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (871342512161/625000000000 : ℝ) ^ (529/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(871342512161/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(529/160:ℚ)) ⟨871342512161, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (529/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(699073747/581900000:ℚ),(2583790557/1163800000:ℚ),(22401/31250:ℚ),(583108287357/2500000000000:ℚ),(402261761287/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0230_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_0_valid : cap_relativeHlawka330Band0Box0230_0.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_0) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_1_valid : cap_relativeHlawka330Band0Box0230_1.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_1) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(276771/12500000:ℚ),(49943/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_2_valid : cap_relativeHlawka330Band0Box0230_2.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_2) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(1232031/100000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_3_valid : cap_relativeHlawka330Band0Box0230_3.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_3) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975465282789/5000000000000:ℚ),(1106291/50000000:ℚ),(1106291/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_4_valid : cap_relativeHlawka330Band0Box0230_4.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_4) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(307787/25000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_5_valid : cap_relativeHlawka330Band0Box0230_5.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_5) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000077/10000000000000:ℚ),(1232031/100000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_6_valid : cap_relativeHlawka330Band0Box0230_6.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_6) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0230_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(276771/12500000:ℚ),(307787/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0230_7_valid : cap_relativeHlawka330Band0Box0230_7.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0230_7) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0230 : ChartReplay 128 109 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 39127267854196273184728770536115920639471161357892143403737574929014837180889899048079208404863289544099013110354386036821447314923442596346860733087479702002984954698828945177164109620482515997495070277843194435232031051427858077443809951952722259261308631541004644381817478096003181800983899585965539259789635134427114826332939613018593745028655466681476815570285660987182535466228932875814963067583011257284190670946124490513493034752566979035472333099159152823529752410604283107185151875597107513388785974372346213726326056406692109336302287732850513705120128060874187616450462565338128627293768222419949059623094677524751646464955186536229757250843471247106627847406289641708277081407537861975942875360565622316002801919394323309964460452903181673306201767544851048703730847280663856113237062383006363612517145936920360760376416151318339184683334538490149454674843656777960737538290091612172378405064452053998283454897254784075148269297436365455286993680867058646814028470775020080265636374266215839886757368717808650613384861244123401100934876208321701601784823827507599128903636176438985287650714801727967627176238261583445135907216625952068450437825830975876439694101053168090955190361152450406263531684045523175870117233667333952040311123368214090421917062473668101874609677613243350342747159722228596789415006240321339160082214423845930456609828564735970724611932624636300433871207437474278424531330472779758242904605222527141406914189955078492238402099760648885209891544859203369459066728383029667725242020530310194809023026254631982369849572600466241295638124655540375332479511787601592441818522588820814662539579010313214480165359790095954431739763452241204983135390471052487552915679647929933281404063220912305765228792067085861912532218108868299004763497278217525452287484764184245176341578009691049790999313826448007006218840708366039641976834113935679691332901115175016599571543849541570548641039891033020751720625996837055318860942702095157237095150301733028441134218560927862425479881504600309020767918355228574809479013676091625633275187099955232331429758308193529929986292788656574943685863931968323667645019293331045838714582196693840359423332883262867185008660016420595740648952535872324461988516174883344605454824040915328157286318208412382659738309535941200017658988633148527821902620506366239359924900085364710746230045760113067760688470075830469284521441264354908616892608329796324086264280702007654088427957873037465687994272494729432872147659903745916220517227098057174138709383482945344418856697016652649333975959565479366538309427571554705744857021683895796133563211349698716948445095641610173667159331491724150230810612706939295052909739386653813777603593687518978011752440212933517201800760576600339897955672283148938894921371233986225441151073797631695520331926477449552223844132687523500 j.val
  caps := ![cap_relativeHlawka330Band0Box0230_0,cap_relativeHlawka330Band0Box0230_1,cap_relativeHlawka330Band0Box0230_2,cap_relativeHlawka330Band0Box0230_3,cap_relativeHlawka330Band0Box0230_4,cap_relativeHlawka330Band0Box0230_5,cap_relativeHlawka330Band0Box0230_6,cap_relativeHlawka330Band0Box0230_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0230_0 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653613249522097349107493111509468046346819206091980904095154136465977992290721269925874501544758982679978047944741744355452188885070355222886635234210029237705467587613309015255034962366373989738379969853376168840108017161711471425866948078821632 (-3060875388706332936539807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_1 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653288939179504274067047654317289945935630944314810117654168850454962339139884376557211984125487975955559549645360584391699082629333952942310626516549456619113990269745617733814251817710782516861016171315213427470394005940991502161019497840730370 (-3060603618983696581785193/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_2 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653461265677504147603483033999259880706821822761664301008725254283771602618564950472029343748190267610994929144770428854102977696702465432842220001672101325935089277833581913684710477173935459931978553455097577384297697827618706390619667022307584 (-244859842031633202909/58190000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_3 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653194362771669680867622805798921939417980681900408687487791300768761431090941625582143841971783868237177983256402386250668115796014327801718039818622794489329471684271042183797520881805575307913244749233488172593572704580291530350830410080805122 (-1530262211596377032421057/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_4 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653303942211978700395596497520421870811659866647602771219289635885803498005931249962635138298779933180989089998926259723842030742677854676358656035085837812883557080822381888909760855481443975264979518156201827284836468525174405470278514113339651 (-3060616175330942707619421/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_5 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653202150804151606950532640886809876573551274423719645153330666962227764316794923522090684972163728132110367881071040185317935402714074390799502603670037291827485568704548705238620293440503588534029245599927070267041441896790038658113480709464323 (-3060530980416779890460193/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_6 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3651972266798324259736153858807081002172390696102072701409378046007557588484255557496985710973529146983206397351662447839668834732145685665008351233110751039146714652966550289282013421663173012657064445293519543893810442846084799039389844993040640 (-191218787871703711037907/45460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_7 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3651816480101750334325507212249108426180878729008869330903406045233651030409960936050483788502154669759134221631098883704583824881191742469844740778679427821643485674485414293575638182353226409422845016293804281320351246778797151408138186943979778 (-1529685048800089277247693/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_8 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3651963384794724947899448467030304019764446269392411808720527314225696975020661569052556679307348354547808104336762219747533982367948612312479138754591296917736941783398778896153887759753547767463893641027502519328712850202979868485651121860075776 (-382436636416390076702311/90921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_9 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3651927179560108485144457800284077937990857806573383444184077779149068691991841731130735542799433722286856699263721119796468976331086077033514003212018864578964463375939135030092337266042476372736773671497649949765963124748041340519223973943009538 (-191216423554759488493343/45460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_10 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3651430230156338997362333467323690867561014976671542613727548269525836645807939481363695222028375065351974870869466618462727012554207119223463631924603068837907801974496526492179001835151929202407789813546066670390973873288476275710953749288640642 (-3059046501791467165064807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_11 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653562197536595950868227698877468983945744600184088996048344231122536939335534768121574994309212721014911646967846905406854018626335303790681239739023224492058255534026615038289298386349178684171610812167933400274169738437508792175052069610021126 (-30608325845605260747/7273750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_12 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3653526383005950538226788841748210224583922476352343512457411939248528877357111236906497588090378006775472871405516802626203141927311516890889824887144971128935405605387650373448387339040105448878929339225097925228577637199398605424062703407554819 (-612160510948600554633989/145475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0230_13 : ReplayLeaf 109 8 := (decodeReplayLeaf 16 3649752156602283935333271463572300620230627265323258817115958126329825220265588333562232588616352135034528212847405180089537215054882495828879474223003229233185314470745400530501052434931140945514422747888192069257074735508988094223422869330464898 (-1528820323414227433209931/363687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0230 : ChartTree 109 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0230_0)
            (.leaf leaf_relativeHlawka330Band0Box0230_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0230_2)
            (.leaf leaf_relativeHlawka330Band0Box0230_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0230_4)
            (.leaf leaf_relativeHlawka330Band0Box0230_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0230_6)
              (.leaf leaf_relativeHlawka330Band0Box0230_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0230_8)
              (.leaf leaf_relativeHlawka330Band0Box0230_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0230_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0230_11)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0230_12)
        (.leaf leaf_relativeHlawka330Band0Box0230_13)))

private def supportIndex_relativeHlawka330Band0Box0230 {n : ℕ} (start : ℕ) (h : start+n≤109)
    (j : Fin n) : Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0230_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0230.support (supportIndex_relativeHlawka330Band0Box0230 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0230_through109 : ∀ j : Fin 45, ((model_relativeHlawka330Band0Box0230.support (supportIndex_relativeHlawka330Band0Box0230 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0230 : ∀ j, ((model_relativeHlawka330Band0Box0230.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0230 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0230_through64 a
    rwa [hEq] at hValid
  by_cases ht109 : j.val<109
  · let a : Fin 45 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0230 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0230_through109 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0230_0_valid : leaf_relativeHlawka330Band0Box0230_0.Valid model_relativeHlawka330Band0Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0230_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_1_valid : leaf_relativeHlawka330Band0Box0230_1.Valid model_relativeHlawka330Band0Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0230_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_2_valid : leaf_relativeHlawka330Band0Box0230_2.Valid model_relativeHlawka330Band0Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0230_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_3_valid : leaf_relativeHlawka330Band0Box0230_3.Valid model_relativeHlawka330Band0Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0230_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_4_valid : leaf_relativeHlawka330Band0Box0230_4.Valid model_relativeHlawka330Band0Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0230_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_5_valid : leaf_relativeHlawka330Band0Box0230_5.Valid model_relativeHlawka330Band0Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0230_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_6_valid : leaf_relativeHlawka330Band0Box0230_6.Valid model_relativeHlawka330Band0Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0230_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_7_valid : leaf_relativeHlawka330Band0Box0230_7.Valid model_relativeHlawka330Band0Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0230_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_8_valid : leaf_relativeHlawka330Band0Box0230_8.Valid model_relativeHlawka330Band0Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0230_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_9_valid : leaf_relativeHlawka330Band0Box0230_9.Valid model_relativeHlawka330Band0Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0230_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_10_valid : leaf_relativeHlawka330Band0Box0230_10.Valid model_relativeHlawka330Band0Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0230_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_11_valid : leaf_relativeHlawka330Band0Box0230_11.Valid model_relativeHlawka330Band0Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0230_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_12_valid : leaf_relativeHlawka330Band0Box0230_12.Valid model_relativeHlawka330Band0Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0230_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0230_13_valid : leaf_relativeHlawka330Band0Box0230_13.Valid model_relativeHlawka330Band0Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0230_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0230 : tree_relativeHlawka330Band0Box0230.Valid model_relativeHlawka330Band0Box0230 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0230_0_valid,leaf_relativeHlawka330Band0Box0230_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0230_2_valid,leaf_relativeHlawka330Band0Box0230_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0230_4_valid,leaf_relativeHlawka330Band0Box0230_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0230_6_valid,leaf_relativeHlawka330Band0Box0230_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0230_8_valid,leaf_relativeHlawka330Band0Box0230_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0230_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0230_11_valid,⟨leaf_relativeHlawka330Band0Box0230_12_valid,leaf_relativeHlawka330Band0Box0230_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0230 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0230.orders model_relativeHlawka330Band0Box0230.signs := by
    simpa only [model_relativeHlawka330Band0Box0230,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0230.orders model_relativeHlawka330Band0Box0230.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0230.orders model_relativeHlawka330Band0Box0230.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0230.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0230_0_valid
    · exact cap_relativeHlawka330Band0Box0230_1_valid
    · exact cap_relativeHlawka330Band0Box0230_2_valid
    · exact cap_relativeHlawka330Band0Box0230_3_valid
    · exact cap_relativeHlawka330Band0Box0230_4_valid
    · exact cap_relativeHlawka330Band0Box0230_5_valid
    · exact cap_relativeHlawka330Band0Box0230_6_valid
    · exact cap_relativeHlawka330Band0Box0230_7_valid
  have hExtra : model_relativeHlawka330Band0Box0230.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0230.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0230,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0230.signs i (model_relativeHlawka330Band0Box0230.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0230 p (529/160 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0230,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0230 valid_relativeHlawka330Band0Box0230
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (529/160 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0230 p ha hb X h he ht

#print axioms solution
