-- Prove2me | solution 1 for Hlawka330.b3r93
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:20:14.407165+00:00
-- url     : https://prove2.me/submissions/7f3d436c-f1fc-43d2-bcfe-edfab399233d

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (559/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219445601851/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (750306466621/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219445601851/1000000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219445601851/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(559/160:ℚ)) ⟨1219445601851, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1711883618969/1250000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1711883618969/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(559/160:ℚ)) ⟨1711883618969, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (559/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(113929547/89700000:ℚ),(6741657249/3214250000:ℚ),(727283/1000000:ℚ),(219445601851/1000000000000:ℚ),(750306466621/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0930_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_0_valid : cap_relativeHlawka330Band3Box0930_0.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_0) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_1_valid : cap_relativeHlawka330Band3Box0930_1.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_1) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(160067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_2_valid : cap_relativeHlawka330Band3Box0930_2.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_2) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(179853/20000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_3_valid : cap_relativeHlawka330Band3Box0930_3.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_3) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(7029/781250:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_4_valid : cap_relativeHlawka330Band3Box0930_4.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_4) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7029/781250:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_5_valid : cap_relativeHlawka330Band3Box0930_5.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_5) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9963041129251/10000000000000:ℚ),(819231/50000000:ℚ),(819231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_6_valid : cap_relativeHlawka330Band3Box0930_6.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_6) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0930_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(179853/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0930_7_valid : cap_relativeHlawka330Band3Box0930_7.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0930_7) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0930 : ChartReplay 128 119 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 159063647397814398188574231093498213757858716473763597367401017389612036235194977359694516522214392830520514523897234287404538816260921732206080371341787500885633162618838687746831672250904451598166661229792431155325334894945307110505559058453824854077103316210938301044675947093208409592419953081282647974232358163982349013612791536793427325046035457157414532538788845251085011074251975875752285859413760006775080953308391659407620126856739066826393729740435422167733525846867815138853819783674759526785311102784577813317931834742922896021971071363380188099840575459016225027350171996951485998586136661828629675011041555964625835988370350982436579099305145336466189551807650996299964872564112385097765058426263931036234127238184018676668971129093731426203291402756424789448398255462333851586721093701542731305088604067093885646739012886368636316322139933410991651919434788130523999827706652547088135906885166439946205975148129733001210979881747352812236134453840135156820874764444831632955623705893308522610140001097118190062707203123866462187834470157444270297016902579465767061688646239899462218195871503195276154436051335164045823213180601806162146221775376614709727297697790831220378590440785212343841133646383909131618050255085738650851955613905964499502724167013887468666306450229389482708978822760653301396331127487792940305602918985012785920839283048234358195511639192143174791722439836607484933108754380616612402595837725625558405265771650723037166857797820514665380002592143767869309162845266618983578155810654112289093916230807825374627411809605391063651294285977621233041363817986067650632764152208686290757215780812194223689515046166801996076291211210961737244514595632048863660465861633339282236480234648849805041081636779690986095205767600651602288766527099003491570534387102771434564748228149981703349302648935186652034853565076982890634872396807186045564128889070764838548128306030098535476411732479577334794529796818181774872830777094933442334906933807360260480383749385403715136612031945320131277627675391564576083404750511581662423617040602592003541379066508221350376911408478310193273871141177642937461839079386388450532493930720845543581624144263968905833096367413364995102268817266447229478590595481094377235611649147082299312576289895212889663503685780035433747447869192226006409020340879784663012903860147658007901789338265713726970253277683345776021968133328585891043616134294517752019309752698034073218121309454324237276978870323666810852652464987003980296652143399378506394300996353633209441723844737970757149276066545396038105321628696188234530780607590087373508894608251088819541649102623899009345805745471296793588500541229750827087534059702343628471927730821074724628349406505930250351793245578602829146378132933098631147855722121607993517728542805612748038887289018341823959653666576854450692836454576548318414370487666753367690835127256138082175406283467244533644929994671790353782195848124789847093161394914726917581674997782656298093503760675533806880508560845602753551313748361051840119808946538733112358214505548693311692376236863349199723672 j.val
  caps := ![cap_relativeHlawka330Band3Box0930_0,cap_relativeHlawka330Band3Box0930_1,cap_relativeHlawka330Band3Box0930_2,cap_relativeHlawka330Band3Box0930_3,cap_relativeHlawka330Band3Box0930_4,cap_relativeHlawka330Band3Box0930_5,cap_relativeHlawka330Band3Box0930_6,cap_relativeHlawka330Band3Box0930_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0930_0 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010447327403083585769456256403587346421103585762311832675265797425475052991333605293707637827973800559093967866713967894029817908898076314495099021890844508563942198016842250628917213716296530808267032695974188818447110634851480431482453145321601 (-2762222774848478793/598000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_1 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010554484478774159379768661296903564353729008406795412575028567726460296228801996992706502346930070743493740626810462932179854312966337884466882248730372090386789476503525320999850023426173604728684959971819556943385131612427475465589310927609985 (-69057414440838509144193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_2 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010897262095714806834448740460338331281106942930091931966027110881087739711619866308229463897134091675005779718921161479253567348810899695559673041221418908072611326394058121622475573599857199483865903094042612031537205804479868139458459020996737 (-172658292036109284842877/37375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_3 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010846861283497572866579774425196311391010273097403309256873395818780169986691248424418093906312397558364173627402435699813638126911785525445480601100858948073723042394417216316620911989792808730548310773914478233785319848571162289561520662450305 (-86328060384346162943079/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_4 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4011004002420503519584042818331288331484473452360227017598519290304632434377839575235206958631207584879787474897533099996315376291806063156976927670295890284794422552481301994146618532020546805800331844692689166885297437426691558177974339159097473 (-345325775755625226501351/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_5 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 3998306618265211540993363425708065309152293431703745981204964940278595512630396781389367438447358063344709205274404621486686720413349273978284270231247891520929309914024585091305194625347692653415963010516928186490916451263679632603232024617418881 (-68846519571784662179193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_6 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4011767281697617244633949504541773539902381414237132803536506840676472741380711565617523945742650912727369924350201854574076634132016234752845420755264201143876825555460994498626529664309062798283255342563757884370971746754462305217932283847827714 (-34539148158208253834193/7475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_7 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4011002856355522750812036107093078519189931655827074102138291096035145787854954052903540654440994768218211970184471510600977437957059886117612008260129237852902648874901759677603289829796292640429238225002169623239064908868570847854233045637456130 (-43165709027678725418079/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_8 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010892990398968563066492111333559148035137251649673076639683657828537248925981697427918339887942179386036796384844864558346532294420319451299666978507991492930071060360097595373721753870352379320735540619834426677015607860806857891089939372368130 (-13812648536258534751/2990000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_9 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4011709926354721450174849090068729248402373626850887966117206406552357412532107365868216798950492954926879756091370238296873945995145152817095062250944234849001106923867104172831934065226279234835452534837602291327503891787874988322884619916206342 (-345386552465653373850717/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_10 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010731238955108240282426607138861368298840845194312639248508281342597713325659817774094113869459834328722908087864729980158422327025199073231861278722942167692667676276500344398550245437354075567495642768399334894663425690001207785221061578731650 (-86325574651496174769267/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_11 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010850898557860924750646762853328187975992438882290098104151663891592777330786737982046145307220803701556341461051909604311551611309811731262848497443008272623753557077986691405446257933197399869390126535827697451650065729608803716599451167154438 (-345312588113637669103419/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_12 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4008490134932376367289798030195697595969425112428837353011592719052551318578647578679035551939670656941041164786927233200064144116053956613725781040490701832686524738554830130979109730514378644155729566675914790260142221661757739878445078839746823 (-345109337152863133634403/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_13 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010531328756778855525629630363714064640284135316887308563566638695193520641293485721095836944932911713152841505134026196391727577296408186788110805294634073630237104230827190212455279415341355408247599390877932932511967944849782861610746581278978 (-86321268075675241150671/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_14 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4010576311807269633639557349610169292637550620880075455975535060309947480602260309280659463533490747082713790408304507781544364921120727575232245866469345608127460509481806335909233043321301702407242170479543102051005280533479194054319488703848710 (-5395139847300970549293/1167968750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0930_15 : ReplayLeaf 119 8 := (decodeReplayLeaf 16 4006487803129590582797543300827660954404778611896649451303120533333654922120545738814879185423854213205827685228961722201130418690980658508528657776338911237584393835204805205745543664177231103843399960587555362167828825380396768354514567528374535 (-86234237546675567224329/18687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0930 : ChartTree 119 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0930_0)
            (.leaf leaf_relativeHlawka330Band3Box0930_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0930_2)
            (.leaf leaf_relativeHlawka330Band3Box0930_3)))
        (.leaf leaf_relativeHlawka330Band3Box0930_4))
      (.leaf leaf_relativeHlawka330Band3Box0930_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0930_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0930_7)
              (.leaf leaf_relativeHlawka330Band3Box0930_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0930_9)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0930_10)
              (.leaf leaf_relativeHlawka330Band3Box0930_11))))
        (.leaf leaf_relativeHlawka330Band3Box0930_12))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0930_13)
          (.leaf leaf_relativeHlawka330Band3Box0930_14))
        (.leaf leaf_relativeHlawka330Band3Box0930_15)))

private def supportIndex_relativeHlawka330Band3Box0930 {n : ℕ} (start : ℕ) (h : start+n≤119)
    (j : Fin n) : Fin 119 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0930_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0930.support (supportIndex_relativeHlawka330Band3Box0930 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0930_through119 : ∀ j : Fin 55, ((model_relativeHlawka330Band3Box0930.support (supportIndex_relativeHlawka330Band3Box0930 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0930 : ∀ j, ((model_relativeHlawka330Band3Box0930.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0930 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0930_through64 a
    rwa [hEq] at hValid
  by_cases ht119 : j.val<119
  · let a : Fin 55 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0930 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0930_through119 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0930_0_valid : leaf_relativeHlawka330Band3Box0930_0.Valid model_relativeHlawka330Band3Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0930_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_1_valid : leaf_relativeHlawka330Band3Box0930_1.Valid model_relativeHlawka330Band3Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0930_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_2_valid : leaf_relativeHlawka330Band3Box0930_2.Valid model_relativeHlawka330Band3Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0930_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_3_valid : leaf_relativeHlawka330Band3Box0930_3.Valid model_relativeHlawka330Band3Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0930_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_4_valid : leaf_relativeHlawka330Band3Box0930_4.Valid model_relativeHlawka330Band3Box0930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0930_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_5_valid : leaf_relativeHlawka330Band3Box0930_5.Valid model_relativeHlawka330Band3Box0930 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0930_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_6_valid : leaf_relativeHlawka330Band3Box0930_6.Valid model_relativeHlawka330Band3Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0930_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_7_valid : leaf_relativeHlawka330Band3Box0930_7.Valid model_relativeHlawka330Band3Box0930 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0930_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_8_valid : leaf_relativeHlawka330Band3Box0930_8.Valid model_relativeHlawka330Band3Box0930 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0930_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_9_valid : leaf_relativeHlawka330Band3Box0930_9.Valid model_relativeHlawka330Band3Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0930_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_10_valid : leaf_relativeHlawka330Band3Box0930_10.Valid model_relativeHlawka330Band3Box0930 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0930_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_11_valid : leaf_relativeHlawka330Band3Box0930_11.Valid model_relativeHlawka330Band3Box0930 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0930_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_12_valid : leaf_relativeHlawka330Band3Box0930_12.Valid model_relativeHlawka330Band3Box0930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0930_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_13_valid : leaf_relativeHlawka330Band3Box0930_13.Valid model_relativeHlawka330Band3Box0930 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0930_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_14_valid : leaf_relativeHlawka330Band3Box0930_14.Valid model_relativeHlawka330Band3Box0930 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0930_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0930_15_valid : leaf_relativeHlawka330Band3Box0930_15.Valid model_relativeHlawka330Band3Box0930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0930_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0930 : tree_relativeHlawka330Band3Box0930.Valid model_relativeHlawka330Band3Box0930 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0930_0_valid,leaf_relativeHlawka330Band3Box0930_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0930_2_valid,leaf_relativeHlawka330Band3Box0930_3_valid⟩⟩,leaf_relativeHlawka330Band3Box0930_4_valid⟩,leaf_relativeHlawka330Band3Box0930_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0930_6_valid,⟨leaf_relativeHlawka330Band3Box0930_7_valid,leaf_relativeHlawka330Band3Box0930_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0930_9_valid,⟨leaf_relativeHlawka330Band3Box0930_10_valid,leaf_relativeHlawka330Band3Box0930_11_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0930_12_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0930_13_valid,leaf_relativeHlawka330Band3Box0930_14_valid⟩,leaf_relativeHlawka330Band3Box0930_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0930 (p : ℝ) (hpa : (559/160 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0930.orders model_relativeHlawka330Band3Box0930.signs := by
    simpa only [model_relativeHlawka330Band3Box0930,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0930.orders model_relativeHlawka330Band3Box0930.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0930.orders model_relativeHlawka330Band3Box0930.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0930.caps j).Valid (559/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0930_0_valid
    · exact cap_relativeHlawka330Band3Box0930_1_valid
    · exact cap_relativeHlawka330Band3Box0930_2_valid
    · exact cap_relativeHlawka330Band3Box0930_3_valid
    · exact cap_relativeHlawka330Band3Box0930_4_valid
    · exact cap_relativeHlawka330Band3Box0930_5_valid
    · exact cap_relativeHlawka330Band3Box0930_6_valid
    · exact cap_relativeHlawka330Band3Box0930_7_valid
  have hExtra : model_relativeHlawka330Band3Box0930.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0930.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0930,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0930.signs i (model_relativeHlawka330Band3Box0930.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0930 p (559/160 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0930,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0930 valid_relativeHlawka330Band3Box0930
private def cap_relativeHlawka330Band3Box0931_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(160067/100000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0931_4_valid : cap_relativeHlawka330Band3Box0931_4.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0931_4) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0931_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(1137/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0931_5_valid : cap_relativeHlawka330Band3Box0931_5.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0931_5) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(3881377/62500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0931_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9989510991751/10000000000000:ℚ),(249817/25000000:ℚ),(160067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0931_6_valid : cap_relativeHlawka330Band3Box0931_6.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0931_6) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1442175783/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1442175783/500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0931_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9979866267991/10000000000000:ℚ),(409801/25000000:ℚ),(291709/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0931_7_valid : cap_relativeHlawka330Band3Box0931_7.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0931_7) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0931_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9965510672933/10000000000000:ℚ),(455857/20000000:ℚ),(79909/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0931_8_valid : cap_relativeHlawka330Band3Box0931_8.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0931_8) (p:=(559/160:ℚ)) (caps:=![⟨(1442175783/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1442175783/500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0931 : ChartReplay 128 114 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 54102202405712509121159661541465748281322532128297438193074506412463744142923009286023247579300075095709980560340957823118249010201949047751892569984026368046554497804326976250662485898395850694532788159000359987639117995888115219600957568319168836409777306186744800653823129762561969464602791818495125200205786394674277594083172462874429378489629342049869870387203285874068286487704291335000384106747959666591285411981299428373592469895822618046573544007592917093407211439506394090016463633614353756632382323996179409849243819969249487236154893714187062954065917620426760081392156715022137996054915978042062786267758190896009103041685323173645861030697442963103353985126273173810057085415511310279840275378593684579881648768102485538010735579635522075988176237844364900948023762465781805012794768527788681617102162649554285212035694732729312911799899743417724564411551060965084585442911185193497030021077711103256688655325019236505069217216964882270978283106211987676127780133885560685436015433458522325329477981225784960026635839655664282097355986429716025748134441948210540970025457097103496542731359324844925970200472763716884323274873344031384828508201370182274864713723040481313362492609907497386124134201944171485977681713136696236347277491418755353599769890819813000201784640787202994305741309042902735839237670082519664379756811616840147947279716236656818300340666229849047490181035290164446174019428578990120337674895239023179999660445690102615241521802431779591368008688165863492339151576629855362028883357274022070621503509975332577224396986593449342656228280349316776566339541672193490257411927206039622787642623652981071429482904948820964899258090000273528406391512562037077532874579917060260377019670237648759920017817579843783024033430595071675783272967514286110624575764092875625948426921951331371387460317450333216653761901187295716418591848821336207767127679905694729455546581224638551744017184351554777149933762278079283700957602606890669037383765382730204306780473004746581233737455272390287396727634605310959363293961165427084141362302293572474719847133601747151971026559561394859328809746000228465596408728957602399510803255559956051277301151892352064915894463991094886974219967095653236127497448568310449098804353998068815802718215368536678025105410665131148448119693266670698820163737406199464749620934033299913193561790449208326568372545170906061972776821200095239382998509749962619611497675724178552619744895375648976517445896845809114907524599579579936257379711630595769948119783279709646138401444755435783146907243496217093162728216897136254056829181914331061964958171749555669106388090600993550394077199832913740042356815985212961898175167130035914395288677096779209750993336883917258512258527985958799993475597813674966230861151922755282208476665930112713040576623391756252253862360984120959676485157205499886867677172109165161772239976783755413646195512992554678084050890993051241521464862828924376385056872864628857743 j.val
  caps := ![cap_relativeHlawka330Band3Box0930_5,cap_relativeHlawka330Band3Box0930_0,cap_relativeHlawka330Band3Box0930_1,cap_relativeHlawka330Band3Box0930_2,cap_relativeHlawka330Band3Box0931_4,cap_relativeHlawka330Band3Box0931_5,cap_relativeHlawka330Band3Box0931_6,cap_relativeHlawka330Band3Box0931_7,cap_relativeHlawka330Band3Box0931_8,cap_relativeHlawka330Band3Box0930_6,cap_relativeHlawka330Band3Box0930_7,cap_relativeHlawka330Band3Box0930_4,cap_relativeHlawka330Band3Box0930_3]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0931_0 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011243425813733715028239481119990541845186854004424073028746143203190992125627512813293886802865631007370985312205910565907656552200913942568670577317613755110877153435884982381068029751028017249032640261317332776269368586912406703670327475101952 (-86336597268864667992357/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_1 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011444195560798592402463282645293759010089330217033999186680543160155831391405160014531051036938019484730746642068829221718483399126934941650773676307939835688470039055674796448755817011839235407436100307016497418677304924487113521820375382155522 (-172681838387044182769623/37375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_2 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4007074744681272309833912843934917279942452652625955438906636659225833636830764994121710836805522699637782397088585168710102008129343119195317786401777156012640930034560091011021265235093939535861341021907165061566758672900146383807318722636279938 (-86246871862855077411829/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_3 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011533744910878108323457678162696759201278690355736320412343333218474242945989163934045715684251085617402679269498992881244339623216276883334059274963946451549935537602842414995592562400149112536594892378212023383965785028877834326435295104000258 (-86342845637328181618079/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_4 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011823933773365504120328897437683490365868053113868647637219324625897714181867465796934983032778484523150710967232129870374449604256528730426832799541601733026457740438586251665725528778988885507912180552218812743001542531596133897758873992487170 (-69079272126321056520369/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_5 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011243920705430204181263113603733368242662749475545414722983700480538882876672923341656659410157934970356272889996761591050271812621247546310845381968553696413397356024461869902561737979934446083455880378207239262701806815599573302460239775981826 (-345346429820828083023021/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_6 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4008218778001275938764016098745252124724626182262712893218207016168191928536722550927957708474097024112935172063477288683576910104656496996105454985745506170133943717324442588928983519289758121801107569659892352960953126370042706093619206049833090 (-86271494766241762180579/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_7 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011091363828346666244547258964685225767035730652310584610423908403309415537956966666029071505185461790238599870270320886864458376357960645697594377509094783672737704683702762269448479696532960907655228107609674950112601926943938394587878437609729 (-345333292888677796233787/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_8 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011662260470299516868051260397619071170633284502573910358673534521523727700672623139833149145610918022745893209585124024914412163049044504450664876593243629860790607427779406484314680748396097075891217653773939124230096917223625307301380961788161 (-345382442079899557531103/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_9 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011505588178057605840053508087653106697516832723618287208577674354895189177183625196007903429753857507564922772350053138896054042465039901451496123944527067326787243277846366068470744985425642306193440161187238297627525276316658082807754350149760 (-345368951035901601648667/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_10 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4010326339406830921547910006189188640158931688377437025662891532496544278365631899991712962843143910765214185614329819727118276623069965763305354581633120062988944475300024936427275831332547104767488042482417103744262371285208514587575716148027520 (-86316857331799038556767/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_11 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4010666955128466759351497267120133807339273504998165156432964265089147265710336249634179572633642637085174892247147480897638169753417973643033686801485325445095842778818988162905882173731197799302158843035901028616401512186704700019580523861696769 (-86324190174539990411829/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_12 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011364960795546124910007289436954688050054103845026660246736840784501733420202895900152781885802856455029540052037682833085848613681871831483731479884392282791472842376394148015626640200477742770586283012338981969865672478336011750699040855744769 (-86339212055913344461829/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_13 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4011829768285994172673827394238040905020042690498704949452701512207758473247516436802387103203659937334538751167780097305469039169493394331196804739220249910906985389979524433610273195443634876937626721667022813555598694339575136389347102707867905 (-345396871391714455823649/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_14 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4010694486734933792785644524583295308268284137484781099932310129324381302552144353910927602398702587457057935875839435969642557060707947988634132083201758159403293487673725781018078356965844700172794782905276773998532547107514594248222805731197056 (-86324781167684062424329/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0931_15 : ReplayLeaf 114 13 := (decodeReplayLeaf 16 4009907739172647837736433715222970214783491982710252215881589997063795131606805199711158270283992027562960166377488528354403930547550958007257317098101989986314227270465958569298316977925660020827089789398677605322612495050606588111601436200849536 (-345231385593836623566213/74750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0931 : ChartTree 114 13 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0931_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0931_1)
              (.leaf leaf_relativeHlawka330Band3Box0931_2))
            (.split 0 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0931_3)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0931_4)
                  (.leaf leaf_relativeHlawka330Band3Box0931_5)))
              (.leaf leaf_relativeHlawka330Band3Box0931_6)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0931_7)
            (.leaf leaf_relativeHlawka330Band3Box0931_8)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0931_9)
          (.leaf leaf_relativeHlawka330Band3Box0931_10)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0931_11)
            (.leaf leaf_relativeHlawka330Band3Box0931_12))
          (.leaf leaf_relativeHlawka330Band3Box0931_13))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0931_14)
          (.leaf leaf_relativeHlawka330Band3Box0931_15))))

private def supportIndex_relativeHlawka330Band3Box0931 {n : ℕ} (start : ℕ) (h : start+n≤114)
    (j : Fin n) : Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0931_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0931.support (supportIndex_relativeHlawka330Band3Box0931 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0931_through114 : ∀ j : Fin 50, ((model_relativeHlawka330Band3Box0931.support (supportIndex_relativeHlawka330Band3Box0931 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0931 : ∀ j, ((model_relativeHlawka330Band3Box0931.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0931 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0931_through64 a
    rwa [hEq] at hValid
  by_cases ht114 : j.val<114
  · let a : Fin 50 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0931 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0931_through114 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0931_0_valid : leaf_relativeHlawka330Band3Box0931_0.Valid model_relativeHlawka330Band3Box0931 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0931_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_1_valid : leaf_relativeHlawka330Band3Box0931_1.Valid model_relativeHlawka330Band3Box0931 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0931_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_2_valid : leaf_relativeHlawka330Band3Box0931_2.Valid model_relativeHlawka330Band3Box0931 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0931_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_3_valid : leaf_relativeHlawka330Band3Box0931_3.Valid model_relativeHlawka330Band3Box0931 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0931_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_4_valid : leaf_relativeHlawka330Band3Box0931_4.Valid model_relativeHlawka330Band3Box0931 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0931_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_5_valid : leaf_relativeHlawka330Band3Box0931_5.Valid model_relativeHlawka330Band3Box0931 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0931_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_6_valid : leaf_relativeHlawka330Band3Box0931_6.Valid model_relativeHlawka330Band3Box0931 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0931_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_7_valid : leaf_relativeHlawka330Band3Box0931_7.Valid model_relativeHlawka330Band3Box0931 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0931_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_8_valid : leaf_relativeHlawka330Band3Box0931_8.Valid model_relativeHlawka330Band3Box0931 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0931_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_9_valid : leaf_relativeHlawka330Band3Box0931_9.Valid model_relativeHlawka330Band3Box0931 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0931_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_10_valid : leaf_relativeHlawka330Band3Box0931_10.Valid model_relativeHlawka330Band3Box0931 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0931_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_11_valid : leaf_relativeHlawka330Band3Box0931_11.Valid model_relativeHlawka330Band3Box0931 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0931_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_12_valid : leaf_relativeHlawka330Band3Box0931_12.Valid model_relativeHlawka330Band3Box0931 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0931_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_13_valid : leaf_relativeHlawka330Band3Box0931_13.Valid model_relativeHlawka330Band3Box0931 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0931_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_14_valid : leaf_relativeHlawka330Band3Box0931_14.Valid model_relativeHlawka330Band3Box0931 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0931_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0931_15_valid : leaf_relativeHlawka330Band3Box0931_15.Valid model_relativeHlawka330Band3Box0931 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0931) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0931_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0931 : tree_relativeHlawka330Band3Box0931.Valid model_relativeHlawka330Band3Box0931 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0931_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0931_1_valid,leaf_relativeHlawka330Band3Box0931_2_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0931_3_valid,⟨leaf_relativeHlawka330Band3Box0931_4_valid,leaf_relativeHlawka330Band3Box0931_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0931_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0931_7_valid,leaf_relativeHlawka330Band3Box0931_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0931_9_valid,leaf_relativeHlawka330Band3Box0931_10_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0931_11_valid,leaf_relativeHlawka330Band3Box0931_12_valid⟩,leaf_relativeHlawka330Band3Box0931_13_valid⟩,⟨leaf_relativeHlawka330Band3Box0931_14_valid,leaf_relativeHlawka330Band3Box0931_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0931 (p : ℝ) (hpa : (559/160 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0931.orders model_relativeHlawka330Band3Box0931.signs := by
    simpa only [model_relativeHlawka330Band3Box0931,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0931.orders model_relativeHlawka330Band3Box0931.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0931.orders model_relativeHlawka330Band3Box0931.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0931.caps j).Valid (559/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0930_5_valid
    · exact cap_relativeHlawka330Band3Box0930_0_valid
    · exact cap_relativeHlawka330Band3Box0930_1_valid
    · exact cap_relativeHlawka330Band3Box0930_2_valid
    · exact cap_relativeHlawka330Band3Box0931_4_valid
    · exact cap_relativeHlawka330Band3Box0931_5_valid
    · exact cap_relativeHlawka330Band3Box0931_6_valid
    · exact cap_relativeHlawka330Band3Box0931_7_valid
    · exact cap_relativeHlawka330Band3Box0931_8_valid
    · exact cap_relativeHlawka330Band3Box0930_6_valid
    · exact cap_relativeHlawka330Band3Box0930_7_valid
    · exact cap_relativeHlawka330Band3Box0930_4_valid
    · exact cap_relativeHlawka330Band3Box0930_3_valid
  have hExtra : model_relativeHlawka330Band3Box0931.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0931.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0931,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0931.signs i (model_relativeHlawka330Band3Box0931.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0931 p (559/160 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0931,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0931 valid_relativeHlawka330Band3Box0931
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (559/160 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0930 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0931 p ha hb X h he ht

#print axioms solution
