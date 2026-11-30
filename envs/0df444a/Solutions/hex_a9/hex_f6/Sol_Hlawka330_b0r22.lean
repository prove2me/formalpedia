-- Prove2me | solution 1 for Hlawka330.b0r22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:56:21.414766+00:00
-- url     : https://prove2.me/submissions/e4b03f0d-8dc5-4634-b300-c6a64ca0f5d9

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
private def cap_relativeHlawka330Band0Box0220_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_0_valid : cap_relativeHlawka330Band0Box0220_0.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_0) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0220_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_1_valid : cap_relativeHlawka330Band0Box0220_1.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_1) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0220_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(276771/12500000:ℚ),(49943/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_2_valid : cap_relativeHlawka330Band0Box0220_2.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_2) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0220_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(1232031/100000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_3_valid : cap_relativeHlawka330Band0Box0220_3.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_3) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0220_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975465282789/5000000000000:ℚ),(1106291/50000000:ℚ),(1106291/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_4_valid : cap_relativeHlawka330Band0Box0220_4.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_4) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0220_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000077/10000000000000:ℚ),(1232031/100000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_5_valid : cap_relativeHlawka330Band0Box0220_5.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_5) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0220_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(307787/25000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0220_6_valid : cap_relativeHlawka330Band0Box0220_6.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0220_6) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0220 : ChartReplay 128 99 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 2609067233145957004746540540503554177257955733224064936756536332201421591285547712064199064018467818885913086705336160030117831763907599843966825510191846518008078856117615056868433358762922557787890389603800113292124052692090834560876142705447624352738314118538403492851100476156092193191409060984994502073974301335369238646587169516500316857767561158814320500410645506629553810381959565426035914545621105610516637468846698480599043079446136258767703622308527557476876954835273390218456388764708734226074113955276598879723047858107231486008392849551615134604327097881102371515766468356808211822349186619813507166745177789821599511209015423243157170599979351319929160455880994332825492152789886988162526494458656115654931084147382402819868127634895922895166892234515049547044138179342485896945922027251167789416654591594982279164289073273452418554479238475099459615344221586457723885386971138648470083049184012585921750910989272961318139375860944437948078906641717366367444187280705348910802677649252013204331699344107643501748726343223827936834004210308861393841490899390403839600320911469577409310548912858527022367978793574091479370681585756941932819983457705862659250517469076293475856948741791140798394334145940281343783705258616558416437555038125760997191004013385457255339574588849493964376917621905088014094261959177789593820602322799041855073781304835651081994981716932264683806161441551078373915211424889263683770328414034074843295926728389556184506107474764211271645457358573953835050914589257214500355947169766996309296127685320811614499984125584295176090774627418628311397917876753427684132110692464232930775763451234032399015250295992882227173957354174858517676307243660612912407470355976373304629499815520272179599972338262639988203576376127429236840062134920845830316945204610313070929752598178989106237459159924361075556906315569889069818356297820029488930149629616526255409048842666144372799683328493985030983060089089240176330115526130630575645961730556915616631163816965451769570413862867798964501820731698588587061994547448548548243154906620221755228398598360903348898086635915447962842405892064171137350118208253501067178982284184179064548815839525784200615478773911495552505707177370259419911490394206408712631876985993972231070175381966738696179387748260838250671597275440090536235178144707018138528107061004037722345224954538579661048871199442777282302939385381949035329872062721101444812049809861785341851818321440472336695537193200411082601763813250927940955129392071268147946692206606067063735487245615719467218875483761661547044508796 j.val
  caps := ![cap_relativeHlawka330Band0Box0220_0,cap_relativeHlawka330Band0Box0220_1,cap_relativeHlawka330Band0Box0220_2,cap_relativeHlawka330Band0Box0220_3,cap_relativeHlawka330Band0Box0220_4,cap_relativeHlawka330Band0Box0220_5,cap_relativeHlawka330Band0Box0220_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0220_0 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653369163728149864286127212219196312645521652547391482704364947485126743389275661576037547530104299291876720093332906717524084195614420020224810552286680338790718426563116477375254789155882673823407322656931640702171563943631397570874637185540352 (-3060670869934254468072693/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_1 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653322070876217689436959360333239810558583255771083839894492402922000598046190133847065057067915580585991365929314619106998274330549238038885516469868377105956864840975723307150018912803785642788322962740258955953682248198149472468002546884169857 (-48970102644740346231/11638000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_2 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653443423529510352480551887299843174381774730279893225769378796730872005737351232986011153545283060300266089851448952264879408124469752340648552632079557988717747036766625622572063536428816847968432892797666906398355135515617508311309601735610497 (-3060733066639584415127307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_3 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653440975117960540529374730641685678442763238342003701745000223617316854070299151080473924553320858926259207546311586998917912914324289429328649176388152751786594677397474377004015794106403278121335623141986800455509546020393454199191533007982721 (-1530365490464415212046057/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_4 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653248175731897122018758306170463315921490297247362287563516074415927506571561695048436689521420944977710541015316856534560838046250671078628824019292501850649098744096069754434749896882737135281906861742902097937509638823680637681485264701710467 (-3060569489992834737105579/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_5 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653311365587421063657258049411240544867775252283618669754058466250797745241529687941250109406542450317167187938816188086234847491841618811491584911736797337198331259962536948687434570994641090875481656815063150190368614604576501490179258281181312 (-3060622395726177994131921/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_6 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653609733186361055313372761145248729039960723977470420043384517889210284653248976388879723228103816221941491118189211435926331979124118019767071257112465443872285833117891458087666040133699621700154105480822121406644524460408362079387693989323012 (-122434898622134363439/29095000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_7 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3651818798278642714014340826065978705192126955626567309202855896256633674422329114760781953117197294290281966232673696326720991299092990921022134430784623309989703077189017385761853587695031659671315531982310094385955177897789827786562827488944388 (-191210748231616660212093/45460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_8 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3651986670751376676712771003990355398249406088479811240894394835137435795897871152618481929899129726564748848533674059265258832492394727287602895425478931361710806131372709751473048962885569440338329665745231733483000545647661457867459059296067844 (-3059512620115864098416181/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_9 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3645314358574819272924759426308100142991820825135825748749019409982020870051456248261927059127892246564373046881399193303415647146357031444414582849013239033255354116434012404917476324272573199165934176984978883370890087952346104844446506391789829 (-3053922858125713880322693/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_10 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3652864712808143674832967740671656532074522208254136635678108338246310582699865968689727657753920234701844165541884945872881593336243397215209968955431765859006638201140666695976613635335946107362704580075206332775560990031640752428099082317541507 (-3060248266601763563253681/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_11 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3653451862735276839767719812951948248708895074165516054079792726486833632378473710853077726368015211729105748660570208168057410535140395825531707749768712740227350499392081117024769829787625963502281639225707078120682126185707099533848839759683846 (-61214803666265490603/14547500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0220_12 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3643021811862614952545292909093233048840029520528602121261529402307577878866157270063303901958163623076966150497095368868845647523298884815291629503403581199709476934185029656445173059678656671379079727001334324542939197964029174646245204970791173 (-1220800868024844743076999/290950000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0220 : ChartTree 99 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0220_0)
            (.leaf leaf_relativeHlawka330Band0Box0220_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0220_2)
            (.leaf leaf_relativeHlawka330Band0Box0220_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0220_4)
            (.leaf leaf_relativeHlawka330Band0Box0220_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0220_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0220_7)
              (.leaf leaf_relativeHlawka330Band0Box0220_8)))))
      (.leaf leaf_relativeHlawka330Band0Box0220_9))
    (.split 2 true
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0220_10)
        (.leaf leaf_relativeHlawka330Band0Box0220_11))
      (.leaf leaf_relativeHlawka330Band0Box0220_12))

private def supportIndex_relativeHlawka330Band0Box0220 {n : ℕ} (start : ℕ) (h : start+n≤99)
    (j : Fin n) : Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0220_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0220.support (supportIndex_relativeHlawka330Band0Box0220 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0220_through99 : ∀ j : Fin 35, ((model_relativeHlawka330Band0Box0220.support (supportIndex_relativeHlawka330Band0Box0220 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0220 : ∀ j, ((model_relativeHlawka330Band0Box0220.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0220 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0220_through64 a
    rwa [hEq] at hValid
  by_cases ht99 : j.val<99
  · let a : Fin 35 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0220 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0220_through99 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0220_0_valid : leaf_relativeHlawka330Band0Box0220_0.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0220_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_1_valid : leaf_relativeHlawka330Band0Box0220_1.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0220_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_2_valid : leaf_relativeHlawka330Band0Box0220_2.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0220_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_3_valid : leaf_relativeHlawka330Band0Box0220_3.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0220_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_4_valid : leaf_relativeHlawka330Band0Box0220_4.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0220_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_5_valid : leaf_relativeHlawka330Band0Box0220_5.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0220_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_6_valid : leaf_relativeHlawka330Band0Box0220_6.Valid model_relativeHlawka330Band0Box0220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0220_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_7_valid : leaf_relativeHlawka330Band0Box0220_7.Valid model_relativeHlawka330Band0Box0220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0220_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_8_valid : leaf_relativeHlawka330Band0Box0220_8.Valid model_relativeHlawka330Band0Box0220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0220_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_9_valid : leaf_relativeHlawka330Band0Box0220_9.Valid model_relativeHlawka330Band0Box0220 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0220_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_10_valid : leaf_relativeHlawka330Band0Box0220_10.Valid model_relativeHlawka330Band0Box0220 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0220_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_11_valid : leaf_relativeHlawka330Band0Box0220_11.Valid model_relativeHlawka330Band0Box0220 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0220_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0220_12_valid : leaf_relativeHlawka330Band0Box0220_12.Valid model_relativeHlawka330Band0Box0220 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0220) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0220_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0220 : tree_relativeHlawka330Band0Box0220.Valid model_relativeHlawka330Band0Box0220 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0220_0_valid,leaf_relativeHlawka330Band0Box0220_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0220_2_valid,leaf_relativeHlawka330Band0Box0220_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0220_4_valid,leaf_relativeHlawka330Band0Box0220_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0220_6_valid,⟨leaf_relativeHlawka330Band0Box0220_7_valid,leaf_relativeHlawka330Band0Box0220_8_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0220_9_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0220_10_valid,leaf_relativeHlawka330Band0Box0220_11_valid⟩,leaf_relativeHlawka330Band0Box0220_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0220 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0220.orders model_relativeHlawka330Band0Box0220.signs := by
    simpa only [model_relativeHlawka330Band0Box0220,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0220.orders model_relativeHlawka330Band0Box0220.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0220.orders model_relativeHlawka330Band0Box0220.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0220.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0220_0_valid
    · exact cap_relativeHlawka330Band0Box0220_1_valid
    · exact cap_relativeHlawka330Band0Box0220_2_valid
    · exact cap_relativeHlawka330Band0Box0220_3_valid
    · exact cap_relativeHlawka330Band0Box0220_4_valid
    · exact cap_relativeHlawka330Band0Box0220_5_valid
    · exact cap_relativeHlawka330Band0Box0220_6_valid
  have hExtra : model_relativeHlawka330Band0Box0220.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0220.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0220,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0220.signs i (model_relativeHlawka330Band0Box0220.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0220 p (529/160 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0220,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0220 valid_relativeHlawka330Band0Box0220
private def cap_relativeHlawka330Band0Box0221_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(49943/20000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0221_4_valid : cap_relativeHlawka330Band0Box0221_4.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0221_4) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0221_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(276771/12500000:ℚ),(307787/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0221_7_valid : cap_relativeHlawka330Band0Box0221_7.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0221_7) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0221 : ChartReplay 128 78 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 1100982847061948849413759886916877287503844877484401334527542140823062343096817640237940267696700696922448426294186296561004074328892169499597857097555650361821726217247944716778960980932623352083746527353984602376851329537278789466332053152515030534351469341888173001728783587035105146784724168176314772430413274439074454810139242309216824728884546909197678727894444049785110775884554091819361150669930203119641724429982149569727211088555906392807787025199535747545602603255324418735734597421195456545087680697710560801153944398680636802675172425987421732360136093840855253102370140206296549479386486272254338492876100064541573527842633409769534123466790727458457130965949567045430152621023257746493838994107953136172899057075281381469269468989002417951648709376513104005343301628102924557497778802824809115761169550225962274183839336441832795801429155997205921466499308367247316869175402304315807035070321560113232185326079084399664137039876896752553244034029884975095979654324307457967800154886451482088223858619792741485562836834777714413068320393334531216761502742180373266957398967969143794316710037454410498438758238953636376036432684473909323592359340925340365140305090353268168174580742948250941706162702338365589777235197569994727474971582811587645836631591698934019735381183910765277972865662838452407598310884933600451161486189359634010160258550111057990261853160555443932750810341244748715956428908637764939232378745372449386910869461696348214628903488178217870593412097264366375820766067234357783316241722941426745244644014590694426417070090823735382070249652566382639758842504377769643010229794670487449554088301968714134376379403059935225237786238652260818698130295339604687407238350227503218221939662631578475599734195595674392159985663199408421255800714117929932603963095927857663350930857267341096746282909335882262485023324238611888257276567184256630885196001877956400059317647021229687391209817151494120611840029551178174501043270784481818387340300487433211848715814938611372871283421285937124317936 j.val
  caps := ![cap_relativeHlawka330Band0Box0220_1,cap_relativeHlawka330Band0Box0220_0,cap_relativeHlawka330Band0Box0220_2,cap_relativeHlawka330Band0Box0220_3,cap_relativeHlawka330Band0Box0221_4,cap_relativeHlawka330Band0Box0220_6,cap_relativeHlawka330Band0Box0220_5,cap_relativeHlawka330Band0Box0221_7,cap_relativeHlawka330Band0Box0220_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0221_0 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3652438845480106238212131062763155152342462215297910628330949367238523233915457391673726627045761834567963765185785617350112729248858373559291300973747254591586329982005638991946440025462251739007457345106010985572267252411799750146130445700260096 (-1529945735073542193846057/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_1 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3651611516798732907199100689744195157901120506219731530680530366530218282478972575360098671269695287787294295124796789429933474703017610013861380237999959032784270319748104664650851969075979058060176130004593723851884160727337865962983916709011584 (-1529599159046094101164807/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_2 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3650758401655295620602152374604380407583695225261781232101938359972085753849966843738145674400763477055400007096956057940695662624749510075107119738859176130255918921267420071478102649459568511739794501211892070265852184517062447371232309129601283 (-1529241811086820848414807/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_3 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3648878125772949103265445298807547277949442563840032203893513938046738370911990564965904834796195100530800154087864438091676992965765198954557310470028248390327526831996233522318869902092650988121520159702999092745551810716927593986656101725106306 (-1528454204453340744450687/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_4 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3653418027771416366874597680071589394114748637025413065837693623183701012097737957400921841876516338617972584484156572371272564938906434850267575243334774938177892589603952586172947235737713907529573994170242124969621288211072820216043176473747718 (-6121423618183301976639609/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_5 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3653596631579878026898415028895186376331523897603009703227691999823275741319010966764591512684693004033791326939516432541694934201401125923035621315174123302209220771873158866567618291411201446678400289201515165859859239066859531055851177058853123 (-1530430703373733337296057/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_6 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3652185981870284839453442245623337727474751372920945503383597053526769348785121631750021848881500537534337275140491714622111974079618882174229545457253976014007351224356701837957939216766061702315744229616774018113269412818940826242517329622425859 (-1529839827172006292041443/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_7 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3652728278981583680836221373849322092621919432257932577928774584566023210468036094451802081082776947147085084261683347845984615270840880256868700372193636776192732737271342076551638841050892358350221911665895849180818510373175041344271106456772867 (-3060133940239700215027307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_8 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3651375739975895935866317270357266999767320157480275370239079037516095295484479790185947482156955701776045921466453647628300901108961258943861807265193310349744443133105652851610487954377915120225764469006708095022884847510590212036189366663340291 (-9788802763784019597/2327600000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_9 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3653278911110924151860279186779587455272368465389236599266322544836605317851549021203507111322520835072224608305063034972825136868640592775709299538079278736048177231481335919968904607064098405065469557918342514247717477395076188118857598421467266 (-1530297621912694700513187/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_10 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3652982757501151266249952258240881377807389740465860954182207126917752895437363956265547814075596416644552751120345017066934098273396172677616543844237219260071158440150407320224259770701409336302991268189480661089857869456074866527078950944727296 (-1530173579801407023336813/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_11 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3651502796907160098749057780520411990533141753108109469734467506421630198631674017587071317087494067796832799048589623045665779722649937341252123148695672554780840169672448122150854963478043491032646392016488553955572392867590137353640895757549696 (-1529553623512852786358557/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_12 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3653489787067363777709190596889047945935088965163131165983019398071364174126124298282570907324217712508236394901198870119261877929719731302626116811060170713385532491441998100472344762854039860764727564347433371034426650120103668905312801077944579 (-3060771879383062980515331/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0221_13 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3651609354903428721836811437490035590324487872678543538848993434361387450300186948995570661359584835729563116096091757272674866811682389134080819619477975573002719856460129276505469600844010862253632564270408908396720370000189022124608143203098754 (-1529598258422249652202569/363687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0221 : ChartTree 78 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0221_0)
            (.leaf leaf_relativeHlawka330Band0Box0221_1))
          (.leaf leaf_relativeHlawka330Band0Box0221_2))
        (.leaf leaf_relativeHlawka330Band0Box0221_3))
      (.leaf leaf_relativeHlawka330Band0Box0221_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0221_5)
            (.leaf leaf_relativeHlawka330Band0Box0221_6))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0221_7)
            (.leaf leaf_relativeHlawka330Band0Box0221_8)))
        (.leaf leaf_relativeHlawka330Band0Box0221_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0221_10)
            (.leaf leaf_relativeHlawka330Band0Box0221_11))
          (.leaf leaf_relativeHlawka330Band0Box0221_12))
        (.leaf leaf_relativeHlawka330Band0Box0221_13)))

private def supportIndex_relativeHlawka330Band0Box0221 {n : ℕ} (start : ℕ) (h : start+n≤78)
    (j : Fin n) : Fin 78 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0221_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0221.support (supportIndex_relativeHlawka330Band0Box0221 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0221_through78 : ∀ j : Fin 14, ((model_relativeHlawka330Band0Box0221.support (supportIndex_relativeHlawka330Band0Box0221 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0221 : ∀ j, ((model_relativeHlawka330Band0Box0221.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0221 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0221_through64 a
    rwa [hEq] at hValid
  by_cases ht78 : j.val<78
  · let a : Fin 14 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0221 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0221_through78 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0221_0_valid : leaf_relativeHlawka330Band0Box0221_0.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0221_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_1_valid : leaf_relativeHlawka330Band0Box0221_1.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0221_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_2_valid : leaf_relativeHlawka330Band0Box0221_2.Valid model_relativeHlawka330Band0Box0221 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0221_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_3_valid : leaf_relativeHlawka330Band0Box0221_3.Valid model_relativeHlawka330Band0Box0221 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0221_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_4_valid : leaf_relativeHlawka330Band0Box0221_4.Valid model_relativeHlawka330Band0Box0221 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0221_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_5_valid : leaf_relativeHlawka330Band0Box0221_5.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0221_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_6_valid : leaf_relativeHlawka330Band0Box0221_6.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0221_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_7_valid : leaf_relativeHlawka330Band0Box0221_7.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band0Box0221_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_8_valid : leaf_relativeHlawka330Band0Box0221_8.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0221_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_9_valid : leaf_relativeHlawka330Band0Box0221_9.Valid model_relativeHlawka330Band0Box0221 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0221_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_10_valid : leaf_relativeHlawka330Band0Box0221_10.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0221_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_11_valid : leaf_relativeHlawka330Band0Box0221_11.Valid model_relativeHlawka330Band0Box0221 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0221_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_12_valid : leaf_relativeHlawka330Band0Box0221_12.Valid model_relativeHlawka330Band0Box0221 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0221_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0221_13_valid : leaf_relativeHlawka330Band0Box0221_13.Valid model_relativeHlawka330Band0Box0221 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0221) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0221_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0221 : tree_relativeHlawka330Band0Box0221.Valid model_relativeHlawka330Band0Box0221 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0221_0_valid,leaf_relativeHlawka330Band0Box0221_1_valid⟩,leaf_relativeHlawka330Band0Box0221_2_valid⟩,leaf_relativeHlawka330Band0Box0221_3_valid⟩,leaf_relativeHlawka330Band0Box0221_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0221_5_valid,leaf_relativeHlawka330Band0Box0221_6_valid⟩,⟨leaf_relativeHlawka330Band0Box0221_7_valid,leaf_relativeHlawka330Band0Box0221_8_valid⟩⟩,leaf_relativeHlawka330Band0Box0221_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0221_10_valid,leaf_relativeHlawka330Band0Box0221_11_valid⟩,leaf_relativeHlawka330Band0Box0221_12_valid⟩,leaf_relativeHlawka330Band0Box0221_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0221 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0221.orders model_relativeHlawka330Band0Box0221.signs := by
    simpa only [model_relativeHlawka330Band0Box0221,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0221.orders model_relativeHlawka330Band0Box0221.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0221.orders model_relativeHlawka330Band0Box0221.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0221.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0220_1_valid
    · exact cap_relativeHlawka330Band0Box0220_0_valid
    · exact cap_relativeHlawka330Band0Box0220_2_valid
    · exact cap_relativeHlawka330Band0Box0220_3_valid
    · exact cap_relativeHlawka330Band0Box0221_4_valid
    · exact cap_relativeHlawka330Band0Box0220_6_valid
    · exact cap_relativeHlawka330Band0Box0220_5_valid
    · exact cap_relativeHlawka330Band0Box0221_7_valid
    · exact cap_relativeHlawka330Band0Box0220_4_valid
  have hExtra : model_relativeHlawka330Band0Box0221.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0221.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0221,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0221.signs i (model_relativeHlawka330Band0Box0221.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0221 p (529/160 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0221,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0221 valid_relativeHlawka330Band0Box0221
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (529/160 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0220 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0221 p ha hb X h he ht

#print axioms solution
