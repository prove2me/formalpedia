-- Prove2me | solution 1 for Hlawka330.b3r43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:47:39.744438+00:00
-- url     : https://prove2.me/submissions/f731102e-1376-4811-a0d2-747d7d30258c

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

def gridExponentsRelative1113d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219990935156, 10219990935159), (10441351902351, 10441351902354), (10664070481151, 10664070481154),
  (10888134548007, 10888134548010), (11113532264881, 11113532264884), (11340252068467, 11340252068470), (11568282659972, 11568282659975),
  (11797612995409, 11797612995412), (12028232276390, 12028232276393), (12260129941355, 12260129941358), (12493295657246, 12493295657249),
  (12727719311571, 12727719311574), (12963391004845, 12963391004848), (13200301043393, 13200301043396), (13438439932477, 13438439932480),
  (13677798369740, 13677798369743), (13918367238947, 13918367238950), (14160137604002, 14160137604005), (14403100703231, 14403100703234),
  (14647247943909, 14647247943912), (14892570897027, 14892570897030), (15139061292278, 15139061292281), (15386711013253, 15386711013256),
  (15635512092839, 15635512092842), (15885456708801, 15885456708804), (16136537179546, 16136537179549), (16388745960056, 16388745960059),
  (16642075637983, 16642075637986), (16896518929896, 16896518929899), (17152068677674, 17152068677677), (17408717845034, 17408717845037),
  (17666459514197, 17666459514200), (17925286882676, 17925286882679), (18185193260180, 18185193260183), (18446172065639, 18446172065642),
  (18708216824329, 18708216824332), (18971321165110, 18971321165113), (19235478817753, 19235478817756), (19500683610369, 19500683610372),
  (19766929466924, 19766929466927), (20034210404840, 20034210404843), (20302520532682, 20302520532685), (20571854047918, 20571854047921),
  (20842205234759, 20842205234762), (21113568462071, 21113568462074), (21385938181352, 21385938181355), (21659308924778, 21659308924781),
  (21933675303314, 21933675303317), (22209032004883, 22209032004886), (22485373792596, 22485373792599), (22762695503032, 22762695503035),
  (23040992044582, 23040992044585), (23320258395835, 23320258395838), (23600489604017, 23600489604020), (23881680783482, 23881680783485),
  (24163827114240, 24163827114243), (24446923840536, 24446923840539), (24730966269471, 24730966269474), (25015949769660, 25015949769663),
  (25301869769929, 25301869769932), (25588721758059, 25588721758062), (25876501279550, 25876501279553), (26165203936439, 26165203936442),
  (26454825386136, 26454825386139)
]

def supportGridRelative1113d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1113d320n64[i.val]!⟩

theorem supportGridValidRelative1113d320n64 : supportGridRelative1113d320n64.Valid (1113/793:ℚ) (1113/793:ℚ) := by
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
private def cap_relativeHlawka330Band3Box0430_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_0_valid : cap_relativeHlawka330Band3Box0430_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_1_valid : cap_relativeHlawka330Band3Box0430_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_1) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_2_valid : cap_relativeHlawka330Band3Box0430_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_2) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_3_valid : cap_relativeHlawka330Band3Box0430_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_3) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_4_valid : cap_relativeHlawka330Band3Box0430_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_5_valid : cap_relativeHlawka330Band3Box0430_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_5) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_6_valid : cap_relativeHlawka330Band3Box0430_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_6) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0430_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0430_7_valid : cap_relativeHlawka330Band3Box0430_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0430_7) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0430 : ChartReplay 64 50 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1113d320n64 (by decide) (1113/793:ℚ) 14444685213423523829809977450781855490975320382010288112511312901245114306835662038571438548597180605690280664208706016514550060818281216412008030243461315526692622324777588779154468009797945080077035423971737528810192853235423971140592151940161559308366699565800987271256253461424502200983450249127448928077776946974842694837680584353710571820078719989185755751320874168809589192736156214580199736849725130444050678182386064656269302405606656926204842223832485210702063935492584168025352731218662854897960857204023620580016104739776479976658194293064390786876167886471715585812782897423725255500891528420452532835101323463425078450996307250380120435538488802988152389769749346567227447213133364114682517355474691481591443485750581022144391299380208283371777208812709602136935036674443453503743492271586057451915482167477718230507437526352982733840936082645026235085949576504303320426601271625473822745558228979776998022582577540573364560283727487368836153495505088813900416200558384802766295353153932784435072940891190397932873439588801840627008099601506708579257128454761518504784716098216954261509626971885416722340529084519571841925002836721910070202781691159140112567154548028476976371371527842842028336652085412200691210021686179066921876691560825350826850223296656871801436908415649597498 j.val
  caps := ![cap_relativeHlawka330Band3Box0430_0,cap_relativeHlawka330Band3Box0430_1,cap_relativeHlawka330Band3Box0430_2,cap_relativeHlawka330Band3Box0430_3,cap_relativeHlawka330Band3Box0430_4,cap_relativeHlawka330Band3Box0430_5,cap_relativeHlawka330Band3Box0430_6,cap_relativeHlawka330Band3Box0430_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0430_0 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3976937090635988557607464033098343122411421806362204116826130342931827124931110178652010312160320827860882633768773979435715891410124490478092915832815161164321213414363710512606970861470842038822826473352531606029786530325449143698239990103908608 (-366096911604577785147503/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_1 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3972511847229449109402738605180788732925007704884449470276100423461320467520524474331759563008687794742811222108197313893555729842670595789238056245938955304171588759730202812158460001288116733975850403643463475111912625990843822026847152913359104 (-114277984188211973589239/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_2 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3972328294504025456575776857850528801574894018872776295595980588236959937247248586714474461212281898774969888558270503046647146547025071096856277636429711075467527444824143289126953868354351138075929814066872137243648590227158471398121871832097024 (-36567264938423320671/7992500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_3 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3976660159661573532711775010913973974303611495622213799564844005641403673784494818138466777405281243517058777099496532262462040829970845656825649938705808352027403520235523344105119865296491027916083880415747096376471640664143089964948178252107906 (-14299664873862698714409/3122070312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_4 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3973920204809081294979030189122684820037586128539060789941017957983088404323361250794422061281004346124376118984450741624981251215147911433977252240020792737000893080002337024776816766276438110733144608452506678107363689378454030819507794119074052 (-457273988562233995657963/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_5 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3976177770492444578154323762630681926705335477428972040511877671785361324905128231572770466844212121389188890126000050515308672925666714152024687159968534283186164475361649049192466003616432771729828123538935113186109387105091686399728125728104708 (-228766884233639959644103/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_6 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3976784169101866187657994675826808029269734258732244746620212346354097147479338478163766608669129311910395186053763189606158696081334932966509011863537337010175997307189436153296490725228458919721590789982516869873387719339153909501796853069893760 (-1830414157963782114434661/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_7 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3973387180405352698973242114665744006710583784759158361567796491122077289911475091912962631156591341284295976180277008744948004194602340671587787160431729573731333206991494982456515386385470401827504098471959928846505480350534228236616000362619143 (-114303163353668645607989/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_8 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3971616041165482449551561368482026556091024024454316336572902506134663961637026657976285863762125035503095075000191383717920824468665319269539336046287694344717360698860017481200977614383383864340895297815476655991071400862134487303816770840232064 (-57126105814343099255557/12488281250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_9 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3975873073489179314888844668981514314205230218528902623329645443487250661326620643109331647147852916086139592042987446515821173296515015715507926899685873668038605717873853974458170295793681356552592762768604681458162738109448382330573901343625344 (-114374674578235495681603/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0430_10 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 3976196680564625632223224867193348441568357958037209194637749098299930901677688558973391016960289090795375602096242653493699003593114663355039729829360543527676340028935540081110099382779432438046317835025996437588223938471418644517404088961888384 (-457535934710753231279537/99906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0430 : ChartTree 50 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0430_0)
              (.leaf leaf_relativeHlawka330Band3Box0430_1))
            (.leaf leaf_relativeHlawka330Band3Box0430_2))
          (.leaf leaf_relativeHlawka330Band3Box0430_3))
        (.leaf leaf_relativeHlawka330Band3Box0430_4))
      (.leaf leaf_relativeHlawka330Band3Box0430_5))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0430_6)
            (.leaf leaf_relativeHlawka330Band3Box0430_7))
          (.leaf leaf_relativeHlawka330Band3Box0430_8))
        (.leaf leaf_relativeHlawka330Band3Box0430_9))
      (.leaf leaf_relativeHlawka330Band3Box0430_10))

private theorem support_relativeHlawka330Band3Box0430 : ∀ j, ((model_relativeHlawka330Band3Box0430.support j).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0430_0_valid : leaf_relativeHlawka330Band3Box0430_0.Valid model_relativeHlawka330Band3Box0430 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0430_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_1_valid : leaf_relativeHlawka330Band3Box0430_1.Valid model_relativeHlawka330Band3Box0430 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0430_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_2_valid : leaf_relativeHlawka330Band3Box0430_2.Valid model_relativeHlawka330Band3Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0430_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_3_valid : leaf_relativeHlawka330Band3Box0430_3.Valid model_relativeHlawka330Band3Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0430_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_4_valid : leaf_relativeHlawka330Band3Box0430_4.Valid model_relativeHlawka330Band3Box0430 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0430_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_5_valid : leaf_relativeHlawka330Band3Box0430_5.Valid model_relativeHlawka330Band3Box0430 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0430_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_6_valid : leaf_relativeHlawka330Band3Box0430_6.Valid model_relativeHlawka330Band3Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0430_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_7_valid : leaf_relativeHlawka330Band3Box0430_7.Valid model_relativeHlawka330Band3Box0430 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0430_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_8_valid : leaf_relativeHlawka330Band3Box0430_8.Valid model_relativeHlawka330Band3Box0430 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0430_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_9_valid : leaf_relativeHlawka330Band3Box0430_9.Valid model_relativeHlawka330Band3Box0430 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0430_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0430_10_valid : leaf_relativeHlawka330Band3Box0430_10.Valid model_relativeHlawka330Band3Box0430 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0430) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0430_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0430 : tree_relativeHlawka330Band3Box0430.Valid model_relativeHlawka330Band3Box0430 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0430_0_valid,leaf_relativeHlawka330Band3Box0430_1_valid⟩,leaf_relativeHlawka330Band3Box0430_2_valid⟩,leaf_relativeHlawka330Band3Box0430_3_valid⟩,leaf_relativeHlawka330Band3Box0430_4_valid⟩,leaf_relativeHlawka330Band3Box0430_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0430_6_valid,leaf_relativeHlawka330Band3Box0430_7_valid⟩,leaf_relativeHlawka330Band3Box0430_8_valid⟩,leaf_relativeHlawka330Band3Box0430_9_valid⟩,leaf_relativeHlawka330Band3Box0430_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0430 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(1113/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0430.orders model_relativeHlawka330Band3Box0430.signs := by
    simpa only [model_relativeHlawka330Band3Box0430,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0430.orders model_relativeHlawka330Band3Box0430.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0430.orders model_relativeHlawka330Band3Box0430.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0430.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0430_0_valid
    · exact cap_relativeHlawka330Band3Box0430_1_valid
    · exact cap_relativeHlawka330Band3Box0430_2_valid
    · exact cap_relativeHlawka330Band3Box0430_3_valid
    · exact cap_relativeHlawka330Band3Box0430_4_valid
    · exact cap_relativeHlawka330Band3Box0430_5_valid
    · exact cap_relativeHlawka330Band3Box0430_6_valid
    · exact cap_relativeHlawka330Band3Box0430_7_valid
  have hExtra : model_relativeHlawka330Band3Box0430.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0430.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0430,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0430.signs i (model_relativeHlawka330Band3Box0430.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0430 p (139/40 : ℝ) (1113/320:ℚ) (1113/793:ℚ) supportGridRelative1113d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1113d320n64,support_relativeHlawka330Band3Box0430,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0430 valid_relativeHlawka330Band3Box0430
private def cap_relativeHlawka330Band3Box0431_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(30119/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0431_0_valid : cap_relativeHlawka330Band3Box0431_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0431_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(40884913/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0431_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998283842697/10000000000000:ℚ),(4761/1562500:ℚ),(41851/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0431_2_valid : cap_relativeHlawka330Band3Box0431_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0431_2) (p:=(139/40:ℚ)) (caps:=![⟨(40884913/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0431 : ChartReplay 64 103 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1113d320n64 (by decide) (1113/793:ℚ) 90788358993147619507764524928859285511039598998123582778935675086062097053414915976700476408283025205107873233910153106381933716457261238425174979139701971391454223171436904007038268684847392105018505999641870622201478686071391191515347228668558461212426697101072322311300819737756190346503003550644211256831728110269635110729095251993400509319455144265357488087965883448210845686074797317178546727656229276295523955830147125527854536908347168662185960866263020045184166804139243460421735221114241875374412016442216488360711164976734361619157211840248650109170040538491888971520561908085861999403827835233616595863327443691404826537478917751103562873062528648810672683021382346077913370796072079021434391809165224852937451179559457826990737562286663612902117226333529712261979229210200963755731594353287428251112725869773818849682248873911494045555482161284077703483431957421332352109774528683838017819067037655108513534136813627990538695122109440539726632935236099405451967879488594859333006006161266637594349879720413200888890358595900444892648568863359851149009935070164376607129423975190431497893038237009991052594423659737777430513410056494163154693932683505729277444968916172010248998973138046661740045450392857938534656435805660787788700839578748601666549075029392225596487099016004675338692227487733137126315725913453805166098359183147805077210777905625249016063362641491655928911817402874752426924412139405547310955064291015755850244339959434604726907969537419564653001100486408873622418969555345752104459658798451724639561133039715406558917478045061379012405311672412569557740127797234532033535588830763540594295323864983292994140963865285442342023751422069812585096859320079270966102474434074604897004218797484281705602086464790575061755211070750576667670226748664668095451423912687848531003404584859862663105985579710720802399445051610723066393558288491845136718618379921446226991211559758446248787460296774493031574654028458319414440808920560451847193440812921634710413273550124517221879920321586957211718744122863273628510081009356072312884166094053029613882870738282079544745235651809220195747880126246353090220927395435438904837294168508587851491577471291407659357921675810134669503007583773899129078429042880049243836139098607171741882443938457641162182490255150031433969393784240938610833449899272615227408672800236781820942160663412175036368906091640037269881233285778820952998677756835243671632846367039144198825299387919606430503803192782585470017983008423754575167099179134165079817022925059487290988007585177974003353864745764392825945551124476780977167422797990306672108300385642922378091348264736666473037592254594987916256924579403527679370 j.val
  caps := ![cap_relativeHlawka330Band3Box0431_0,cap_relativeHlawka330Band3Box0430_0,cap_relativeHlawka330Band3Box0431_2,cap_relativeHlawka330Band3Box0430_3,cap_relativeHlawka330Band3Box0430_1,cap_relativeHlawka330Band3Box0430_2,cap_relativeHlawka330Band3Box0430_7,cap_relativeHlawka330Band3Box0430_6,cap_relativeHlawka330Band3Box0430_5,cap_relativeHlawka330Band3Box0430_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0431_0 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3975787118615631032686200465897186730297750093491934048746882990255165598494264378420301371238828060537323245134052179253339937141022260983614915692048099473461360834657283178283919272603440171930149084170213257022245652785887609668558768388456577 (-365991060272009901957503/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_1 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3975825016900786137357071517328928466123189459519039010700348439012298815504649784085362653542476980985399341723902390883582402402164489172373992501655046024440535183324728205952305715290969649771647602003784491155404142362557430757626143309406466 (-3659945432790404331543959/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_2 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3977229233018329689249712919007629474902529419731284580087892965097563089122021030097112186755740447454162265036621133373313721965697554028788692638797129770755414127816609971717470123391974733295128338938120068762454164573673271134983488659890434 (-146449520908968760527/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_3 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3973414112932398130372755422935614901061968467799395437122709557274418968733555781167910880104843610390452630070288874114490843787539962040900621180848251227425934102643914069012214213913202435263464968167987669342562060207111430150641415548936449 (-365772601528609028754997/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_4 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976442641737631781997157793938208318975913994003923156933309421115084681510117216578268319756850041491411078736666728499218482136182149535734141613336499385422193395382108737376149178396117056651810296201656665855027680358522081844886065464844545 (-366051399455899623059997/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_5 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3973299636668990609690488784686736152793099617754415191150284705829854900209352493665513338656429162414933314362687557462385681907853302776960290826125803537447819611163173478000148727595677928737885225519113315879398241185809846247986822657974529 (-1828810309892191456019337/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_6 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976601501972109349669721692239305643392332999851360248582608127969894356015840694532205624480611649716563089730188511317096365047037760110766688924174737181329470700045967586799607816844614449148806770181312386692245386471737133339153869896364160 (-228791257673982018218397/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_7 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976093404481709741138316514238112130828244448104485049232751505264969570398881020941173418975474532174020862617588510842305535471773108823172168487583470494965818359239633732356533739804535462383074219237908453287647890078123953913815595308392576 (-1830096235763204650547161/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_8 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3974897615909057097738741338933830357089995481346976751373198236994714506961333096240591060557039392015276813327916959825239818841786443645341261751934535980189515954585350007803780748451702352298977751262771912923928582257359674503685462887604484 (-457386463329644148292037/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_9 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976622547892662926556388766241380258638145061908351981963478363697039641158564935706478624349703169598806058698887171699617462970495567910164177279501115477159935499236684173621491737768935245543408344125384122526831159406157439720080918487605505 (-1830339769926895838219337/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_10 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976667609083947481174067433276898795065453503507028416850468042876757714990190613342355281665902068566299341171436124684337219414320193167574182831483557650457910021271481279928615239486564594981942806534120168547865158764801868853259589559886084 (-457590124212679710604537/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_11 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3975785113001914744916675976408103418202779691400068392607092198090923796260530724908073993891616805133071455755884248259581076502484878233036934114200958550902206530120453136113485456810643526851909614025101772488397279575446860336118529628152069 (-73198172582730792999/15985000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_12 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3977220012404621393377420210651750167701023312859335023383481735318922146270475273913960144738812755825082638033028623014069324961377140597749241083977195250394501665543864618098947339417260010054701824138792941330641251898146050065122514602922114 (-1830614791733001723090309/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_13 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976520053217688792279071262525392166026613247713962471976718158397044909618096528939726984051794264971088910797993264549131016586455553733374935256757033968455459345077022846445894200798527408016188873021240218009504803548206398617762399021826178 (-457573151147229842645463/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_14 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3975566891810825869926357656910783092255594964647010758689769741380022956391947198085637853239612009306742919127173201094261381678557641586489151592111707153579448573880929679919211836743191869985612644962258384887189908633290782987514151482536066 (-146388311776557736593/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0431_15 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3976152452875144818177291461816571246589906426876278430416322717251518435421778466350405465672238974079776038081509946213427254428727006819195369761623143123411731498219461649978361476165657958629609879254358067112325652200021966911012647837798530 (-457530845224668004605243/99906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0431 : ChartTree 103 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0431_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0431_1)
                  (.leaf leaf_relativeHlawka330Band3Box0431_2)))
              (.leaf leaf_relativeHlawka330Band3Box0431_3))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0431_4)
              (.leaf leaf_relativeHlawka330Band3Box0431_5)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0431_6)
              (.leaf leaf_relativeHlawka330Band3Box0431_7))
            (.leaf leaf_relativeHlawka330Band3Box0431_8)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0431_9)
          (.leaf leaf_relativeHlawka330Band3Box0431_10)))
      (.leaf leaf_relativeHlawka330Band3Box0431_11))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0431_12)
          (.leaf leaf_relativeHlawka330Band3Box0431_13))
        (.leaf leaf_relativeHlawka330Band3Box0431_14))
      (.leaf leaf_relativeHlawka330Band3Box0431_15))

private def supportIndex_relativeHlawka330Band3Box0431 {n : ℕ} (start : ℕ) (h : start+n≤103)
    (j : Fin n) : Fin 103 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0431_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0431.support (supportIndex_relativeHlawka330Band3Box0431 0 (by decide) j)).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0431_through103 : ∀ j : Fin 39, ((model_relativeHlawka330Band3Box0431.support (supportIndex_relativeHlawka330Band3Box0431 64 (by decide) j)).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0431 : ∀ j, ((model_relativeHlawka330Band3Box0431.support j).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0431 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0431_through64 a
    rwa [hEq] at hValid
  by_cases ht103 : j.val<103
  · let a : Fin 39 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0431 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0431_through103 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0431_0_valid : leaf_relativeHlawka330Band3Box0431_0.Valid model_relativeHlawka330Band3Box0431 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0431_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_1_valid : leaf_relativeHlawka330Band3Box0431_1.Valid model_relativeHlawka330Band3Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0431_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_2_valid : leaf_relativeHlawka330Band3Box0431_2.Valid model_relativeHlawka330Band3Box0431 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0431_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_3_valid : leaf_relativeHlawka330Band3Box0431_3.Valid model_relativeHlawka330Band3Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0431_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_4_valid : leaf_relativeHlawka330Band3Box0431_4.Valid model_relativeHlawka330Band3Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0431_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_5_valid : leaf_relativeHlawka330Band3Box0431_5.Valid model_relativeHlawka330Band3Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0431_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_6_valid : leaf_relativeHlawka330Band3Box0431_6.Valid model_relativeHlawka330Band3Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0431_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_7_valid : leaf_relativeHlawka330Band3Box0431_7.Valid model_relativeHlawka330Band3Box0431 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0431_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_8_valid : leaf_relativeHlawka330Band3Box0431_8.Valid model_relativeHlawka330Band3Box0431 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0431_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_9_valid : leaf_relativeHlawka330Band3Box0431_9.Valid model_relativeHlawka330Band3Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0431_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_10_valid : leaf_relativeHlawka330Band3Box0431_10.Valid model_relativeHlawka330Band3Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0431_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_11_valid : leaf_relativeHlawka330Band3Box0431_11.Valid model_relativeHlawka330Band3Box0431 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0431_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_12_valid : leaf_relativeHlawka330Band3Box0431_12.Valid model_relativeHlawka330Band3Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0431_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_13_valid : leaf_relativeHlawka330Band3Box0431_13.Valid model_relativeHlawka330Band3Box0431 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0431_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_14_valid : leaf_relativeHlawka330Band3Box0431_14.Valid model_relativeHlawka330Band3Box0431 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0431_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0431_15_valid : leaf_relativeHlawka330Band3Box0431_15.Valid model_relativeHlawka330Band3Box0431 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0431) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0431_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0431 : tree_relativeHlawka330Band3Box0431.Valid model_relativeHlawka330Band3Box0431 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0431_0_valid,⟨leaf_relativeHlawka330Band3Box0431_1_valid,leaf_relativeHlawka330Band3Box0431_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0431_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0431_4_valid,leaf_relativeHlawka330Band3Box0431_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0431_6_valid,leaf_relativeHlawka330Band3Box0431_7_valid⟩,leaf_relativeHlawka330Band3Box0431_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0431_9_valid,leaf_relativeHlawka330Band3Box0431_10_valid⟩⟩,leaf_relativeHlawka330Band3Box0431_11_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0431_12_valid,leaf_relativeHlawka330Band3Box0431_13_valid⟩,leaf_relativeHlawka330Band3Box0431_14_valid⟩,leaf_relativeHlawka330Band3Box0431_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0431 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(1113/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0431.orders model_relativeHlawka330Band3Box0431.signs := by
    simpa only [model_relativeHlawka330Band3Box0431,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0431.orders model_relativeHlawka330Band3Box0431.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0431.orders model_relativeHlawka330Band3Box0431.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0431.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0431_0_valid
    · exact cap_relativeHlawka330Band3Box0430_0_valid
    · exact cap_relativeHlawka330Band3Box0431_2_valid
    · exact cap_relativeHlawka330Band3Box0430_3_valid
    · exact cap_relativeHlawka330Band3Box0430_1_valid
    · exact cap_relativeHlawka330Band3Box0430_2_valid
    · exact cap_relativeHlawka330Band3Box0430_7_valid
    · exact cap_relativeHlawka330Band3Box0430_6_valid
    · exact cap_relativeHlawka330Band3Box0430_5_valid
    · exact cap_relativeHlawka330Band3Box0430_4_valid
  have hExtra : model_relativeHlawka330Band3Box0431.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0431.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0431,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0431.signs i (model_relativeHlawka330Band3Box0431.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0431 p (139/40 : ℝ) (1113/320:ℚ) (1113/793:ℚ) supportGridRelative1113d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1113d320n64,support_relativeHlawka330Band3Box0431,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0431 valid_relativeHlawka330Band3Box0431
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(1113/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0430 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0431 p ha hb X h he ht

#print axioms solution
