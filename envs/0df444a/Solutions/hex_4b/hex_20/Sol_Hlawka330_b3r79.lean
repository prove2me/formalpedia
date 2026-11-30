-- Prove2me | solution 1 for Hlawka330.b3r79
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:52:57.903708+00:00
-- url     : https://prove2.me/submissions/1f576bfa-12b6-4e53-b3ea-877620b696dc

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0790_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_0_valid : cap_relativeHlawka330Band3Box0790_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_1_valid : cap_relativeHlawka330Band3Box0790_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_2_valid : cap_relativeHlawka330Band3Box0790_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_2) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_3_valid : cap_relativeHlawka330Band3Box0790_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_3) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_4_valid : cap_relativeHlawka330Band3Box0790_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_4) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_5_valid : cap_relativeHlawka330Band3Box0790_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_5) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_6_valid : cap_relativeHlawka330Band3Box0790_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_6) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_7_valid : cap_relativeHlawka330Band3Box0790_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_7) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0790_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2490672264863/2500000000000:ℚ),(1654929/100000000:ℚ),(1654929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0790_8_valid : cap_relativeHlawka330Band3Box0790_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0790_8) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0790 : ChartReplay 128 86 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 726454532283986563613964420981192550385223627937164416219277660304799349628862156544466695754867165936086856745259633742436642073441203731584770161864087787346712899453714301725413798080309870726169076209705880444435555416075461168687043646165223607259521945272509201222940449700566353757827831729192406799359982200231575587892869777486785910475820502048662707508688197493141248088032786272027285370058604207083530108383362424015552159276428666662156133057640867877690749125399745011933831906603716007547063479591585709427515093714165830579681798408092448011107309324252240031944312069736955275303317441396172368606188105988670999051289276506316802433224964215158840928798980027159478112329448639950592834041149985467096358504896887006291467921595913432860772993032792738477821699141921867934481270117657793774977469219817401831747899882180933407662985829627872071397749036416178461975150217047620992822679987855766770023064006383299071794201517815261501664753630483466768606714780362429302059823126259274702207182501950207675705390309089470684516942398721909298355944624554472223527228695989181891814181955161910784470002439948483981248420036602041035735833764029401251098443345445230327810513164101660820083480523796984528625261203715482775767201689597633185623656047452591081166849420407127906332628386467571432124337146564243951527283098996974007684239135447495974177547195353576931370839582316859333757034467032839053006786949324816108453449044681916717958324802419876372545971482315134445494175461420749176013887890248620708171349369733084399475724908416928345809797003140822782550407698044759265907347044720213337885904894959236657912818658036445234299042260833270975294615119091464656656893024382900420251471972165083297835514538975704481437151873859580904661671973983092142926133263278690393148288231678499302938432426386478388719908420542590728947425978188070803417492632757596515934119779361048182365109677613664263259076316644494736736962303209975897837342592825541455702086843441245734998795897028707667830584734475680888320743872958129263237712259606046706765244618813536609753653060321671057913862728045290811492055148865813519294288981914633453637587101853673772335182113322577553362115312811295126527302448704 j.val
  caps := ![cap_relativeHlawka330Band3Box0790_0,cap_relativeHlawka330Band3Box0790_1,cap_relativeHlawka330Band3Box0790_2,cap_relativeHlawka330Band3Box0790_3,cap_relativeHlawka330Band3Box0790_4,cap_relativeHlawka330Band3Box0790_5,cap_relativeHlawka330Band3Box0790_6,cap_relativeHlawka330Band3Box0790_7,cap_relativeHlawka330Band3Box0790_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0790_0 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999281763282157684225424980928510271963951076672836030706024479657926063500158186036608611391774666320229184632736229703431525894779732820263648431901713415862864916696369044798867031422588642983309871620533339215750789315261355814678386349990017 (-16421250939266380063/3565000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_1 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999243265917579873983808672375650315936198627131497804326099676660320048901455313373872749552705238695375429590083962950837432725684316290358422833990954642962537197692595694296039211619966357395966529439435056054489827856922716903143268808532097 (-82105463856460196647373/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_2 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999222923264173586898121125995859558970539028405880486213605076325711604998935603132431106408105262511348362914498241146725992350109615211497012333792204207171256928570627244331224234171127833844963993863374570136952942287945493955661489990824065 (-16421009169565636910983/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_3 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999267124906722877638973656743548403215096911216261567806038507391047551508424421765867362230997477638461200889457033443447078536879179388507739513538351426912663267241558757019273494076979498163756422627256210867017177945144952610355168355618945 (-16421190772903479031483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_4 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999210550971769038904505117141002823204086505308474246208706486577227840352549179211788633312394345458989724686165427627314652947106172144926754380062668268661131546549835066318036162269170142162470266732762611157596856974118511354011703797710977 (-3284191700914880801/713000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_5 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3987851900948534694104865121982862915651772744585155286037646262662699822612772469882675018570927979254974197010883507708908174603772305076398940039138913139058209490236730836531390382241505595745762119885019586096805344264175542892380176551678081 (-32748638732968835076983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_6 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999989849111679996012143926183375639474530340542760523578253062573370492509194891201620148264966451868653229517776807189623583121474649501993056480167415115044719802572495298289370419570337780193895881475878666564244813693029599671130985873891586 (-164241582927462539910169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_7 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999726228119198862007047967583881234317587386604664658100398289142529498952227495686957922235351763840091862531756585446655431393960959759050622795900749816032071362801099927344218536044105986967231849164421200420612240538130944052303346201092354 (-32846151689196783539/7130000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_8 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999982842487139601376865970465763726944649430612087433046357529619657292793302984956114037855444998106903347310945007888037316727778114982156762109081195238830902370064585725959134607942568401876581972322505274478968358443753074536584861412581640 (-32848259129146537397111/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_9 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999953956440240860926047123934968517714352204650481518102404122075783770302642496631231831547301927645435334514603996256789731988167197126652702326307792252887753564863158839920451277880411512460053563519477647289211655434533588023890045372031240 (-164240108642277666645169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_10 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999486335881204238833676637322590174390991301533635158069029300007915992636356870523707829548223071861430432390197851080677848124285115158784909641784206498938818697414795234083345009417400516851076843092205622437078765497727889672034173010927874 (-4105522711992473406109/891250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_11 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999207894184768368584000137682850403290857738104079399206676604472289883911668351026894046746616180565437377099086778000479559187636899739913263571996044696147552356220969192124881555847934089294355471365423615869096689870839290081398805465034883 (-82104737464773188069873/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_12 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999489305231381032408086020366646289257828363525289563887747622402981922018921679864292077168017935271594018438571442233007370562404065745770092402911688701234094813490070076767037342830612785119324558307779317174517234515587982478093739721056520 (-41055257425387985040367/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_13 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3999395848841595187150469772589399954026450415313753578479166086387742234378515975486647699507719432961452675310705493873602783743942112352195538462124357689065769994020671678333686036765475286845257922016695687769688422704889321710569468612141320 (-41054298159950528562133/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0790_14 : ReplayLeaf 86 9 := (decodeReplayLeaf 16 3997820686713415099070027910327557496102602057367621158318377678910937530110996826355998633826826779473138631095845559875491325352741186960171356693612823072037101019567147335071391350569817510045415031884611004111700303612490800943535497611927813 (-32830503080172134682983/7130000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0790 : ChartTree 86 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0790_0)
            (.leaf leaf_relativeHlawka330Band3Box0790_1))
          (.leaf leaf_relativeHlawka330Band3Box0790_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0790_3)
          (.leaf leaf_relativeHlawka330Band3Box0790_4)))
      (.leaf leaf_relativeHlawka330Band3Box0790_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0790_6)
            (.leaf leaf_relativeHlawka330Band3Box0790_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0790_8)
            (.leaf leaf_relativeHlawka330Band3Box0790_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0790_10)
            (.leaf leaf_relativeHlawka330Band3Box0790_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0790_12)
            (.leaf leaf_relativeHlawka330Band3Box0790_13))))
      (.leaf leaf_relativeHlawka330Band3Box0790_14))

private def supportIndex_relativeHlawka330Band3Box0790 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0790_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0790.support (supportIndex_relativeHlawka330Band3Box0790 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0790_through86 : ∀ j : Fin 22, ((model_relativeHlawka330Band3Box0790.support (supportIndex_relativeHlawka330Band3Box0790 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0790 : ∀ j, ((model_relativeHlawka330Band3Box0790.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0790 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0790_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0790 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0790_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0790_0_valid : leaf_relativeHlawka330Band3Box0790_0.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0790_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_1_valid : leaf_relativeHlawka330Band3Box0790_1.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0790_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_2_valid : leaf_relativeHlawka330Band3Box0790_2.Valid model_relativeHlawka330Band3Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0790_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_3_valid : leaf_relativeHlawka330Band3Box0790_3.Valid model_relativeHlawka330Band3Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0790_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_4_valid : leaf_relativeHlawka330Band3Box0790_4.Valid model_relativeHlawka330Band3Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0790_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_5_valid : leaf_relativeHlawka330Band3Box0790_5.Valid model_relativeHlawka330Band3Box0790 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0790_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_6_valid : leaf_relativeHlawka330Band3Box0790_6.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0790_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_7_valid : leaf_relativeHlawka330Band3Box0790_7.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0790_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_8_valid : leaf_relativeHlawka330Band3Box0790_8.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0790_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_9_valid : leaf_relativeHlawka330Band3Box0790_9.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0790_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_10_valid : leaf_relativeHlawka330Band3Box0790_10.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0790_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_11_valid : leaf_relativeHlawka330Band3Box0790_11.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0790_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_12_valid : leaf_relativeHlawka330Band3Box0790_12.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0790_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_13_valid : leaf_relativeHlawka330Band3Box0790_13.Valid model_relativeHlawka330Band3Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0790_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0790_14_valid : leaf_relativeHlawka330Band3Box0790_14.Valid model_relativeHlawka330Band3Box0790 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0790) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0790_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0790 : tree_relativeHlawka330Band3Box0790.Valid model_relativeHlawka330Band3Box0790 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0790_0_valid,leaf_relativeHlawka330Band3Box0790_1_valid⟩,leaf_relativeHlawka330Band3Box0790_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0790_3_valid,leaf_relativeHlawka330Band3Box0790_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0790_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0790_6_valid,leaf_relativeHlawka330Band3Box0790_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0790_8_valid,leaf_relativeHlawka330Band3Box0790_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0790_10_valid,leaf_relativeHlawka330Band3Box0790_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0790_12_valid,leaf_relativeHlawka330Band3Box0790_13_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0790_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0790 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0790.orders model_relativeHlawka330Band3Box0790.signs := by
    simpa only [model_relativeHlawka330Band3Box0790,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0790.orders model_relativeHlawka330Band3Box0790.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0790.orders model_relativeHlawka330Band3Box0790.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0790.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0790_0_valid
    · exact cap_relativeHlawka330Band3Box0790_1_valid
    · exact cap_relativeHlawka330Band3Box0790_2_valid
    · exact cap_relativeHlawka330Band3Box0790_3_valid
    · exact cap_relativeHlawka330Band3Box0790_4_valid
    · exact cap_relativeHlawka330Band3Box0790_5_valid
    · exact cap_relativeHlawka330Band3Box0790_6_valid
    · exact cap_relativeHlawka330Band3Box0790_7_valid
    · exact cap_relativeHlawka330Band3Box0790_8_valid
  have hExtra : model_relativeHlawka330Band3Box0790.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0790.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0790,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0790.signs i (model_relativeHlawka330Band3Box0790.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0790 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0790,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0790 valid_relativeHlawka330Band3Box0790
private def model_relativeHlawka330Band3Box0791 : ChartReplay 128 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 8926209851518055081912577363269799639132007401718390472580024351677381474340018654159374689384725063350829281403376405084558777190254128188679331421395636694128690861204853412481123038510767652557332565090377650479197869109768103327969448919779079270675821311425258378053483905792158409682121485819186588153775728162096575964673677027227067884120147024076106454249256446530620269066702901998432275167625383123440928000383945906633841502581674222297229846110724066659374031318671321137005238755357452839072640256109911742117879901061056129546140753102381659617509955409138013083820445939064601847053283103442259271698810744062541769655656185255782301229633090641354231183170161446386605236623539131471868072933309647555238120375612185114424531171818962669973734142732114367794413264691782052254842341880 j.val
  caps := ![cap_relativeHlawka330Band3Box0790_6,cap_relativeHlawka330Band3Box0790_4,cap_relativeHlawka330Band3Box0790_0,cap_relativeHlawka330Band3Box0790_7,cap_relativeHlawka330Band3Box0790_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0791_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3999934551476363642266357532342715688400168053720095978927205957860104778985263640972749583499511795441439582676779358427324428777238416842586229633983919861357567692558883553254695062276266672730440394326378436979176533171764803556333482812727552 (-32847862527611702625017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0791_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 4000300901566201459992354444656198539326679700369664051127419463112637266295923596735775573668731896148145013219365921383778410034559972051179102584565218223408297895097859397743722113478429780756700808342386338999032123621929205892087032487960834 (-32850871394335316568983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0791_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3998978264437736193102238621888638912274336974755327908354311622838379390032983015924342652346803749225134239997664339522714674081227307853270678294338508537222950739615460659848674715677228393929407310100228033421464748640730655974946839731454080 (-16420004696155265166517/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0791_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 4000335231421758147229488068171328572512792296386746684100961301018310806985132884869653625325856569899092796750545936190258987676534272194171428367321755999264495172188979722436252023262120881757800318860433871390126039585097251943567441298284800 (-16425576307007761633/3565000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0791 : ChartTree 31 5 :=
  .split 2 true
    (.leaf leaf_relativeHlawka330Band3Box0791_0)
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0791_1)
        (.leaf leaf_relativeHlawka330Band3Box0791_2))
      (.leaf leaf_relativeHlawka330Band3Box0791_3))

private theorem support_relativeHlawka330Band3Box0791 : ∀ j, ((model_relativeHlawka330Band3Box0791.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0791_0_valid : leaf_relativeHlawka330Band3Box0791_0.Valid model_relativeHlawka330Band3Box0791 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0791) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true false) leaf_relativeHlawka330Band3Box0791_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0791_1_valid : leaf_relativeHlawka330Band3Box0791_1.Valid model_relativeHlawka330Band3Box0791 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0791) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0791_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0791_2_valid : leaf_relativeHlawka330Band3Box0791_2.Valid model_relativeHlawka330Band3Box0791 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0791) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0791_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0791_3_valid : leaf_relativeHlawka330Band3Box0791_3.Valid model_relativeHlawka330Band3Box0791 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0791) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0791_3 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0791 : tree_relativeHlawka330Band3Box0791.Valid model_relativeHlawka330Band3Box0791 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0791_0_valid,⟨⟨leaf_relativeHlawka330Band3Box0791_1_valid,leaf_relativeHlawka330Band3Box0791_2_valid⟩,leaf_relativeHlawka330Band3Box0791_3_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0791 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0791.orders model_relativeHlawka330Band3Box0791.signs := by
    simpa only [model_relativeHlawka330Band3Box0791,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0791.orders model_relativeHlawka330Band3Box0791.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0791.orders model_relativeHlawka330Band3Box0791.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0791.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0790_6_valid
    · exact cap_relativeHlawka330Band3Box0790_4_valid
    · exact cap_relativeHlawka330Band3Box0790_0_valid
    · exact cap_relativeHlawka330Band3Box0790_7_valid
    · exact cap_relativeHlawka330Band3Box0790_5_valid
  have hExtra : model_relativeHlawka330Band3Box0791.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0791.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0791,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0791.signs i (model_relativeHlawka330Band3Box0791.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0791 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0791,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0791 valid_relativeHlawka330Band3Box0791
private def model_relativeHlawka330Band3Box0792 : ChartReplay 128 32 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 1574849097290011981131170000327331468106513321764474902679433174936343884711386894300341125128160361261033698059131962612370215864813062108869153137180457053458704052485862285657883770568282530586235836622123064923653402759584219664147100965978760148806572599021909411837542411340029134878775274288848725498373426598663767151527731319359291534050507769340185521826921134915517872709698392234609531748254059256916353110046884115808392384773145502671964693464204355538520926737635628230936964224384739779020004430829762410565587402196670303099594369942200918249460351641131910673587904838909370319957361575968298817273174211379923336490686823630957096479814756576654217118395699963417518770678533850358261630968450748264190439231071701406775909231922093604907207907289877668895130249934448969071255338981837474511580938146768876425 j.val
  caps := ![cap_relativeHlawka330Band3Box0790_0,cap_relativeHlawka330Band3Box0790_6,cap_relativeHlawka330Band3Box0790_2,cap_relativeHlawka330Band3Box0790_8,cap_relativeHlawka330Band3Box0790_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0792_0 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3999872351404232423816348053480486800811532438358661014542220550114610314333698963574081491790222595553869244885460921722075964302824696966946100855731942782262655469534512605200903683237970655180063794832349145625375831738697657322544334601109633 (-32847352271953832579/7130000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0792_1 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3999671763985686786635748182091231199948326005180792315930937250151371587369867798945799331810152988981468409453783873158580642824372260920837430825675311184333812631161772289754399151725569356632142663946359214186461683515456932816889258518339842 (-164228523780637214044831/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0792_2 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3998993501892592707769391889375216731983704285395739938560025139485433919980212044251125204247539414255815576051339356465044934934124330724099777691786199923469855127804912260982472752155015815804040589918895558902864846748065710340031856599195907 (-164200675313302776686383/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0792_3 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3999569946530928477309151635480697189867819538574671066496375977959498244935016572958388862027634455687355095820032626744997828884757954786566788129392209775413255175172949924969591765444888600645929640576961120550015035050173682292586858625982722 (-1313794714699158977/285200000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0792_4 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3998732094889278541424211049605972266010118051958620343585107155065549235944004876075539135786643202691456261801630996958793956377199954903269951351014343183034253358275220594799915255051491937134063677458485390284558568356449456318761912024260867 (-41047484492917603560367/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0792_5 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3999772253046945238061005034266832454774520534385357632170733470049789790809910517807048900631045448991323688054601181538068002349142147715435308711821403220118042735967181552793535871750386169039060918511853510255742065080187592344452217408938244 (-32846529689059844709983/7130000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0792 : ChartTree 32 5 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0792_0)
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0792_1)
          (.leaf leaf_relativeHlawka330Band3Box0792_2))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0792_3)
          (.leaf leaf_relativeHlawka330Band3Box0792_4)))
      (.leaf leaf_relativeHlawka330Band3Box0792_5))

private theorem support_relativeHlawka330Band3Box0792 : ∀ j, ((model_relativeHlawka330Band3Box0792.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0792_0_valid : leaf_relativeHlawka330Band3Box0792_0.Valid model_relativeHlawka330Band3Box0792 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0792) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0792_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0792_1_valid : leaf_relativeHlawka330Band3Box0792_1.Valid model_relativeHlawka330Band3Box0792 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0792) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0792_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0792_2_valid : leaf_relativeHlawka330Band3Box0792_2.Valid model_relativeHlawka330Band3Box0792 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0792) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0792_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0792_3_valid : leaf_relativeHlawka330Band3Box0792_3.Valid model_relativeHlawka330Band3Box0792 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0792) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0792_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0792_4_valid : leaf_relativeHlawka330Band3Box0792_4.Valid model_relativeHlawka330Band3Box0792 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0792) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0792_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0792_5_valid : leaf_relativeHlawka330Band3Box0792_5.Valid model_relativeHlawka330Band3Box0792 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0792) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0792_5 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0792 : tree_relativeHlawka330Band3Box0792.Valid model_relativeHlawka330Band3Box0792 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0792_0_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0792_1_valid,leaf_relativeHlawka330Band3Box0792_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0792_3_valid,leaf_relativeHlawka330Band3Box0792_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0792_5_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0792 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0792.orders model_relativeHlawka330Band3Box0792.signs := by
    simpa only [model_relativeHlawka330Band3Box0792,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0792.orders model_relativeHlawka330Band3Box0792.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0792.orders model_relativeHlawka330Band3Box0792.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0792.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0790_0_valid
    · exact cap_relativeHlawka330Band3Box0790_6_valid
    · exact cap_relativeHlawka330Band3Box0790_2_valid
    · exact cap_relativeHlawka330Band3Box0790_8_valid
    · exact cap_relativeHlawka330Band3Box0790_5_valid
  have hExtra : model_relativeHlawka330Band3Box0792.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0792.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0792,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0792.signs i (model_relativeHlawka330Band3Box0792.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0792 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0792,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0792 valid_relativeHlawka330Band3Box0792
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0790 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0791 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0792 p ha hb X h he ht

#print axioms solution
