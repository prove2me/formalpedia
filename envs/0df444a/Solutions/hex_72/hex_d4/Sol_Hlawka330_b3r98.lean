-- Prove2me | solution 1 for Hlawka330.b3r98
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:23:50.96516+00:00
-- url     : https://prove2.me/submissions/55befd00-5ef9-48aa-b4d5-98561a19f878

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

def gridExponentsRelative7d2n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109545632238, 10109545632241), (10219431470762, 10219431470765), (10329655942937, 10329655942940),
  (10440217495370, 10440217495373), (10551114593524, 10551114593527), (10662345721351, 10662345721354), (10773909380934, 10773909380937),
  (10885804092135, 10885804092138), (10998028392256, 10998028392259), (11110580835706, 11110580835709), (11223459993681, 11223459993684),
  (11336664453846, 11336664453849), (11450192820032, 11450192820035), (11564043711935, 11564043711938), (11678215764826, 11678215764829),
  (11792707629269, 11792707629272), (11907517970841, 11907517970844), (12022645469865, 12022645469868), (12138088821148, 12138088821151),
  (12253846733720, 12253846733723), (12369917930588, 12369917930591), (12486301148492, 12486301148495), (12602995137663, 12602995137666),
  (12719998661592, 12719998661595), (12837310496807, 12837310496810), (12954929432642, 12954929432645), (13072854271031, 13072854271034),
  (13191083826289, 13191083826292), (13309616924907, 13309616924910), (13428452405353, 13428452405356), (13547589117871, 13547589117874),
  (13667025924289, 13667025924292), (13786761697835, 13786761697838), (13906795322944, 13906795322947), (14027125695085, 14027125695088),
  (14147751720584, 14147751720587), (14268672316447, 14268672316450), (14389886410197, 14389886410200), (14511392939706, 14511392939709),
  (14633190853036, 14633190853039), (14755279108277, 14755279108280), (14877656673397, 14877656673400), (15000322526087, 15000322526090),
  (15123275653618, 15123275653621), (15246515052690, 15246515052693), (15370039729293, 15370039729296), (15493848698570, 15493848698573),
  (15617940984678, 15617940984681), (15742315620655, 15742315620658), (15866971648290, 15866971648293), (15991908117995, 15991908117998),
  (16117124088681, 16117124088684), (16242618627631, 16242618627634), (16368390810385, 16368390810388), (16494439720617, 16494439720620),
  (16620764450022, 16620764450025), (16747364098204, 16747364098207), (16874237772560, 16874237772563), (17001384588176, 17001384588179),
  (17128803667715, 17128803667718), (17256494141317, 17256494141320), (17384455146494, 17384455146497), (17512685828026, 17512685828029),
  (17641185337869, 17641185337872), (17769952835049, 17769952835052), (17898987485575, 17898987485578), (18028288462339, 18028288462342),
  (18157854945027, 18157854945030), (18287686120030, 18287686120033), (18417781180351, 18417781180354), (18548139325524, 18548139325527),
  (18678759761523, 18678759761526), (18809641700681, 18809641700684), (18940784361609, 18940784361612), (19072186969112, 19072186969115),
  (19203848754111, 19203848754114), (19335768953565, 19335768953568), (19467946810396, 19467946810399), (19600381573409, 19600381573412),
  (19733072497223, 19733072497226), (19866018842196, 19866018842199), (19999219874355, 19999219874358), (20132674865321, 20132674865324),
  (20266383092248, 20266383092251), (20400343837748, 20400343837751), (20534556389827, 20534556389830), (20669020041820, 20669020041823),
  (20803734092326, 20803734092329), (20938697845144, 20938697845147), (21073910609211, 21073910609214), (21209371698541, 21209371698544),
  (21345080432165, 21345080432168), (21481036134070, 21481036134073), (21617238133141, 21617238133144), (21753685763108, 21753685763111),
  (21890378362481, 21890378362484), (22027315274502, 22027315274505), (22164495847087, 22164495847090), (22301919432772, 22301919432775),
  (22439585388662, 22439585388665), (22577493076377, 22577493076380), (22715641861999, 22715641862002), (22854031116028, 22854031116031),
  (22992660213324, 22992660213327), (23131528533066, 23131528533069), (23270635458695, 23270635458698), (23409980377875, 23409980377878),
  (23549562682443, 23549562682446), (23689381768360, 23689381768363), (23829437035671, 23829437035674), (23969727888456, 23969727888459),
  (24110253734788, 24110253734791), (24251013986690, 24251013986693), (24392008060092, 24392008060095), (24533235374789, 24533235374792),
  (24674695354398, 24674695354401), (24816387426320, 24816387426323), (24958311021700, 24958311021703), (25100465575381, 25100465575384),
  (25242850525876, 25242850525879), (25385465315319, 25385465315322), (25528309389434, 25528309389437), (25671382197493, 25671382197496),
  (25814683192285, 25814683192288), (25958211830072, 25958211830075), (26101967570560, 26101967570563), (26245949876860, 26245949876863),
  (26390158215456, 26390158215459)
]

def supportGridRelative7d2n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative7d2n128[i.val]!⟩

theorem supportGridValidRelative7d2n128 : supportGridRelative7d2n128.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1119/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219229415893/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1498926875387/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219229415893/1000000000000 : ℝ) ^ (1119/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219229415893/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1119/320:ℚ)) ⟨1219229415893, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13691221034317/10000000000000 : ℝ) ^ (1119/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13691221034317/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1119/320:ℚ)) ⟨13691221034317, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1119/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3271732387/2573700000:ℚ),(4495495803/2144750000:ℚ),(727283/1000000:ℚ),(219229415893/1000000000000:ℚ),(1498926875387/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0980_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(19871/12500000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_0_valid : cap_relativeHlawka330Band3Box0980_0.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_0) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000149/2000000000000:ℚ),(28169/100000000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_1_valid : cap_relativeHlawka330Band3Box0980_1.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_1) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000149/2000000000000:ℚ),(19871/12500000:ℚ),(28169/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_2_valid : cap_relativeHlawka330Band3Box0980_2.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_2) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(289767/100000000:ℚ),(158961/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_3_valid : cap_relativeHlawka330Band3Box0980_3.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_3) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(158961/100000000:ℚ),(289767/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_4_valid : cap_relativeHlawka330Band3Box0980_4.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_4) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_5 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(3521/12500000:ℚ),(289767/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_5_valid : cap_relativeHlawka330Band3Box0980_5.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_5) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1599476829/1600000000:ℚ),(144877/50000000:ℚ),(144877/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_6_valid : cap_relativeHlawka330Band3Box0980_6.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_6) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996319679787/2000000000000:ℚ),(158889/100000000:ℚ),(203887/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_7_valid : cap_relativeHlawka330Band3Box0980_7.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_7) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996319679787/2000000000000:ℚ),(203887/12500000:ℚ),(158889/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_8_valid : cap_relativeHlawka330Band3Box0980_8.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_8) (p:=(1119/320:ℚ)) (caps:=![⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111879/12500000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_9_valid : cap_relativeHlawka330Band3Box0980_9.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_9) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_10 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(19871/12500000:ℚ),(111879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_10_valid : cap_relativeHlawka330Band3Box0980_10.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_10) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981598398329/10000000000000:ℚ),(203887/12500000:ℚ),(89459/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_11_valid : cap_relativeHlawka330Band3Box0980_11.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_11) (p:=(1119/320:ℚ)) (caps:=![⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111879/12500000:ℚ),(111879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_12_valid : cap_relativeHlawka330Band3Box0980_12.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_12) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0980_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981598398329/10000000000000:ℚ),(89459/10000000:ℚ),(203887/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0980_13_valid : cap_relativeHlawka330Band3Box0980_13.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0980_13) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0980 : ChartReplay 128 82 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 20787408516062196818220562109906024018698222064900784896775107454537295330413996814945426276388451190983245903552706719613514871751976453234563935162236876636582055725210574661921999293458862780155481611351651896942213679257390456533504580186032915439321573036824639387290250155298040707764131048417850689672928246543227616393586498155381199934637007010505458371293705470622615549381969812213380633925544765259960456304862443798518009093278575853798980021283453721099061733648294607088199548946273725152795151198509435813414130294016359039673214472021829104736817344682724473446673096533232672822188694905505202763963557100191794044238333933368872216351233021717582896098497332897886955405449517922085012253869876813540546749128851366381427444556756660347184079549643275913449061025360505494222461855450876331188185867087450301592179454510377020901328893351305592542885411185049216752733789049312214071426968254685247038392906538112142033989407752550168170206021947098976872208710629645743705156165880814091821841465834491249661986768151752601555022124374129659185465270669126897007777542684775672118388140783478919932981539246199037789498335348288143200702597136988891384264375556530142584486472923696762600840871178156291145860563457823936382663740164358030182884947583064480897586811496181189098074475111964798078355119404066518674231460020324856234748117321886263720706451767156471786374612731041273719938753154204233598777321530705757577184439908865027427150752667996482729800261909565358510597376802309444311938902100813929988442018582296132933153947717402633597228222253153092812964789217541055889146178945538072202869699824682291547112331416732733476548944267083271867083014105227701796820899471904162477416494982162776455638619366526095387285556223331828543727275917125076030695496093849632439834047263103324780732863344252020882302695192450040696091978048822225723588439010615090635561277937728406524097427063769666344967598504448628371739519689006436292235659932184931788970757246680319419763326255958964560460762744105345994501488050173053826703777972469063193958859167217866308617255214337511306437053640863340 j.val
  caps := ![cap_relativeHlawka330Band3Box0980_0,cap_relativeHlawka330Band3Box0980_1,cap_relativeHlawka330Band3Box0980_2,cap_relativeHlawka330Band3Box0980_3,cap_relativeHlawka330Band3Box0980_4,cap_relativeHlawka330Band3Box0980_5,cap_relativeHlawka330Band3Box0980_6,cap_relativeHlawka330Band3Box0980_7,cap_relativeHlawka330Band3Box0980_8,cap_relativeHlawka330Band3Box0980_9,cap_relativeHlawka330Band3Box0980_10,cap_relativeHlawka330Band3Box0980_11,cap_relativeHlawka330Band3Box0980_12,cap_relativeHlawka330Band3Box0980_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0980_0 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4016931346312706445087637450699925197548178341812634198574628184278908493778505674566214875138411723266884197612851539213060516942319262972960242607634799812337852073379012490024937092394491716186624039030451798212838853198715140253172876759605504 (-9922835434665756730164453/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_1 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4016584661656058858586903480375740245698448523492909741507499635289715898741435434473413270811447300002270107190677661269666935614320252791724822261921679708144835482392579867607599557175272533675853550774698131533913975810436606069624884304752771 (-992197914236449750122001/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_2 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4017419596041394966463322979181348052396779439991695570773158271427228612815485435557455305416974841512077117467459848341538862517765383333084268706489945079858697532482080426633259473651531122401469389601439597008168412134525330725875415709458692 (-992404150326784312539501/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_3 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4016238419797245074715487180396726482449549483676343009225178050310987903583357953162580902905611849858237750089667644744710649327556057101385735825819066075102586767972076103236429065813079862704106866451779749013350790017732134731475812224024705 (-992112368214234797100751/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_4 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4017567985409458110128884815825675112380445153619551124028673177680491452380751325664510868071551587203008759028791948178222074942847745760214565059663387525983392117246772569446551688317890129338870504635555123246822512518095018915812717899358470 (-496220407098269171167563/107237500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_5 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4012728699981726966395627751918943546215157767048621462239815312017595670854212114230845591906864653066000147927075993379404871624401365318394227477999661479515553294317662411632771431124250764652173159675663021458111982007331557270675951847809280 (-1239056725626441846569833/268093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_6 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4016666422973655682787452964618761419420932474469642546856928471858398531034864995233268648792235334583024990901623222766591861491070179467616841715877571628605056415445049286709785986645095492561791604798365614280276287603703119976516102781214976 (-9922181103591880528195263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_7 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4012302363808924216834490266537815974960724297021281425892514380900136403564975200198388109635507267819669841530521374201442634104476694407035672297754139832185378738804906191196694069287461055025344502416400388957309158534321877854448363165262080 (-1982280145633753180214413/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_8 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4017562046709103096292155676996454547916136416283278746128240165383849629430922557168435321903977930868691761755742060724256577469233172866753478735718405734710142750149546831454830774617657685145414721082057404902580675602962193930131789023678594 (-1240549170786173194638583/268093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_9 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4017082027810730680253649429485611268746345001121230018705060999224673035963572422563244550983897364190570268383478824923067789827225942931810847024279626314931200903743868400168125205427278723510561014078438119078214800986282552932193722671898890 (-992320759165462817287967/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_10 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4017529904795782480462037193338232634648745434462717221665899621194618383839730576150860881899068320016446123365773396767739572409518123107319893383924485840872100227673986301954855896521932475209363971582349153268592780683593357717065580325810304 (-9924314105452171664405127/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_11 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4013119950937962205817039491314023374666486733159357971422723253218775783009474298977984141665416499519122164429338150356090006398902537968279190971879714695575330409694646591999493216824165991218502551620983982746728988050022647085187228408246400 (-991342038186818158855467/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_12 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4017326868965687474194207601826934753531872228116735032898208493142809113171753676162554770919566000607553699737796273704485255877248852554090284618516383586569277186478285130348387760243286623802663078592448694779195784493817438697386997282644096 (-1984762484817534137140347/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_13 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4015925570104459235169124086797239272519106280918659214508359785179548213870995703836523611316056140732892909339581724817780487939724965046720793010066946799801923345173917974130742333618785259944529203657302738630604885276064825638253770740146304 (-992035089990321960590467/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0980_14 : ReplayLeaf 82 14 := (decodeReplayLeaf 16 4016559213804102370104023926910810045584853035746430826185857868749938130501012939462031110763830351451222315148563994536333155949680787944729543623450206675291766153278601427619256164625649390279164525231693611557695215911047267460479426449711372 (-992191615325850284977967/214475000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0980 : ChartTree 82 14 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0980_0)
                (.split 0 true
                  (.leaf leaf_relativeHlawka330Band3Box0980_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band3Box0980_2)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka330Band3Box0980_3)
                      (.leaf leaf_relativeHlawka330Band3Box0980_4)))))
              (.leaf leaf_relativeHlawka330Band3Box0980_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0980_6)
              (.leaf leaf_relativeHlawka330Band3Box0980_7)))
          (.leaf leaf_relativeHlawka330Band3Box0980_8))
        (.leaf leaf_relativeHlawka330Band3Box0980_9))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0980_10)
            (.leaf leaf_relativeHlawka330Band3Box0980_11))
          (.leaf leaf_relativeHlawka330Band3Box0980_12))
        (.leaf leaf_relativeHlawka330Band3Box0980_13)))
    (.leaf leaf_relativeHlawka330Band3Box0980_14)

private def supportIndex_relativeHlawka330Band3Box0980 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0980_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0980.support (supportIndex_relativeHlawka330Band3Box0980 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0980_through82 : ∀ j : Fin 18, ((model_relativeHlawka330Band3Box0980.support (supportIndex_relativeHlawka330Band3Box0980 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0980 : ∀ j, ((model_relativeHlawka330Band3Box0980.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0980 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0980_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0980 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0980_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0980_0_valid : leaf_relativeHlawka330Band3Box0980_0.Valid model_relativeHlawka330Band3Box0980 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0980_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_1_valid : leaf_relativeHlawka330Band3Box0980_1.Valid model_relativeHlawka330Band3Box0980 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0980_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_2_valid : leaf_relativeHlawka330Band3Box0980_2.Valid model_relativeHlawka330Band3Box0980 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0980_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_3_valid : leaf_relativeHlawka330Band3Box0980_3.Valid model_relativeHlawka330Band3Box0980 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0980_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_4_valid : leaf_relativeHlawka330Band3Box0980_4.Valid model_relativeHlawka330Band3Box0980 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0980_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_5_valid : leaf_relativeHlawka330Band3Box0980_5.Valid model_relativeHlawka330Band3Box0980 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0980_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_6_valid : leaf_relativeHlawka330Band3Box0980_6.Valid model_relativeHlawka330Band3Box0980 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0980_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_7_valid : leaf_relativeHlawka330Band3Box0980_7.Valid model_relativeHlawka330Band3Box0980 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0980_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_8_valid : leaf_relativeHlawka330Band3Box0980_8.Valid model_relativeHlawka330Band3Box0980 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0980_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_9_valid : leaf_relativeHlawka330Band3Box0980_9.Valid model_relativeHlawka330Band3Box0980 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0980_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_10_valid : leaf_relativeHlawka330Band3Box0980_10.Valid model_relativeHlawka330Band3Box0980 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0980_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_11_valid : leaf_relativeHlawka330Band3Box0980_11.Valid model_relativeHlawka330Band3Box0980 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0980_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_12_valid : leaf_relativeHlawka330Band3Box0980_12.Valid model_relativeHlawka330Band3Box0980 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0980_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_13_valid : leaf_relativeHlawka330Band3Box0980_13.Valid model_relativeHlawka330Band3Box0980 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0980_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0980_14_valid : leaf_relativeHlawka330Band3Box0980_14.Valid model_relativeHlawka330Band3Box0980 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0980) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0980_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0980 : tree_relativeHlawka330Band3Box0980.Valid model_relativeHlawka330Band3Box0980 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0980_0_valid,⟨leaf_relativeHlawka330Band3Box0980_1_valid,⟨leaf_relativeHlawka330Band3Box0980_2_valid,⟨leaf_relativeHlawka330Band3Box0980_3_valid,leaf_relativeHlawka330Band3Box0980_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0980_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0980_6_valid,leaf_relativeHlawka330Band3Box0980_7_valid⟩⟩,leaf_relativeHlawka330Band3Box0980_8_valid⟩,leaf_relativeHlawka330Band3Box0980_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0980_10_valid,leaf_relativeHlawka330Band3Box0980_11_valid⟩,leaf_relativeHlawka330Band3Box0980_12_valid⟩,leaf_relativeHlawka330Band3Box0980_13_valid⟩⟩,leaf_relativeHlawka330Band3Box0980_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0980 (p : ℝ) (hpa : (1119/320 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0980.orders model_relativeHlawka330Band3Box0980.signs := by
    simpa only [model_relativeHlawka330Band3Box0980,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0980.orders model_relativeHlawka330Band3Box0980.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0980.orders model_relativeHlawka330Band3Box0980.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0980.caps j).Valid (1119/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0980_0_valid
    · exact cap_relativeHlawka330Band3Box0980_1_valid
    · exact cap_relativeHlawka330Band3Box0980_2_valid
    · exact cap_relativeHlawka330Band3Box0980_3_valid
    · exact cap_relativeHlawka330Band3Box0980_4_valid
    · exact cap_relativeHlawka330Band3Box0980_5_valid
    · exact cap_relativeHlawka330Band3Box0980_6_valid
    · exact cap_relativeHlawka330Band3Box0980_7_valid
    · exact cap_relativeHlawka330Band3Box0980_8_valid
    · exact cap_relativeHlawka330Band3Box0980_9_valid
    · exact cap_relativeHlawka330Band3Box0980_10_valid
    · exact cap_relativeHlawka330Band3Box0980_11_valid
    · exact cap_relativeHlawka330Band3Box0980_12_valid
    · exact cap_relativeHlawka330Band3Box0980_13_valid
  have hExtra : model_relativeHlawka330Band3Box0980.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0980.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0980,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0980.signs i (model_relativeHlawka330Band3Box0980.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0980 p (1119/320 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0980,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0980 valid_relativeHlawka330Band3Box0980
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1119/320 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0980 p ha hb X h he ht

#print axioms solution
