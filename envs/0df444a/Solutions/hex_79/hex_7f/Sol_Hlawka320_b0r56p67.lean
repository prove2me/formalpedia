-- Prove2me | solution 1 for Hlawka320.b0r56p67
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:39:53.825259+00:00
-- url     : https://prove2.me/submissions/2431c5e3-7c75-4fca-b612-7532397c68c8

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

def gridExponentsRelative1031d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113485627626, 10113485627629), (10227367891807, 10227367891810), (10341645111739, 10341645111742),
  (10456315626538, 10456315626541), (10571377794858, 10571377794861), (10686829994511, 10686829994514), (10802670622106, 10802670622109),
  (10918898092692, 10918898092695), (11035510839410, 11035510839413), (11152507313159, 11152507313162), (11269885982265, 11269885982268),
  (11387645332159, 11387645332162), (11505783865070, 11505783865073), (11624300099716, 11624300099719), (11743192571010, 11743192571013),
  (11862459829770, 11862459829773), (11982100442437, 11982100442440), (12102112990800, 12102112990803), (12222496071727, 12222496071730),
  (12343248296902, 12343248296905), (12464368292573, 12464368292576), (12585854699298, 12585854699301), (12707706171705, 12707706171708),
  (12829921378251, 12829921378254), (12952499000993, 12952499000996), (13075437735356, 13075437735359), (13198736289917, 13198736289920),
  (13322393386185, 13322393386188), (13446407758390, 13446407758393), (13570778153275, 13570778153278), (13695503329897, 13695503329900),
  (13820582059425, 13820582059428), (13946013124949, 13946013124952), (14071795321293, 14071795321296), (14197927454826, 14197927454829),
  (14324408343281, 14324408343284), (14451236815584, 14451236815587), (14578411711674, 14578411711677), (14705931882336, 14705931882339),
  (14833796189038, 14833796189041), (14962003503763, 14962003503766), (15090552708856, 15090552708859), (15219442696864, 15219442696867),
  (15348672370386, 15348672370389), (15478240641921, 15478240641924), (15608146433728, 15608146433731), (15738388677675, 15738388677678),
  (15868966315104, 15868966315107), (15999878296693, 15999878296696), (16131123582317, 16131123582320), (16262701140925, 16262701140928),
  (16394609950399, 16394609950402), (16526848997438, 16526848997441), (16659417277427, 16659417277430), (16792313794317, 16792313794320),
  (16925537560506, 16925537560509), (17059087596721, 17059087596724), (17192962931905, 17192962931908), (17327162603100, 17327162603103),
  (17461685655343, 17461685655346), (17596531141548, 17596531141551), (17731698122412, 17731698122415), (17867185666297, 17867185666300),
  (18002992849138, 18002992849141), (18139118754337, 18139118754340), (18275562472668, 18275562472671), (18412323102174, 18412323102177),
  (18549399748077, 18549399748080), (18686791522684, 18686791522687), (18824497545293, 18824497545296), (18962516942104, 18962516942107),
  (19100848846132, 19100848846135), (19239492397115, 19239492397118), (19378446741437, 19378446741440), (19517711032035, 19517711032038),
  (19657284428322, 19657284428325), (19797166096105, 19797166096108), (19937355207506, 19937355207509), (20077850940879, 20077850940882),
  (20218652480743, 20218652480746), (20359759017694, 20359759017697), (20501169748341, 20501169748344), (20642883875227, 20642883875230),
  (20784900606761, 20784900606764), (20927219157144, 20927219157147), (21069838746302, 21069838746305), (21212758599816, 21212758599819),
  (21355977948857, 21355977948860), (21499496030116, 21499496030119), (21643312085745, 21643312085748), (21787425363287, 21787425363290),
  (21931835115617, 21931835115620), (22076540600881, 22076540600884), (22221541082429, 22221541082432), (22366835828763, 22366835828766),
  (22512424113472, 22512424113475), (22658305215178, 22658305215181), (22804478417477, 22804478417480), (22950943008882, 22950943008885),
  (23097698282769, 23097698282772), (23244743537325, 23244743537328), (23392078075487, 23392078075490), (23539701204899, 23539701204902),
  (23687612237852, 23687612237855), (23835810491237, 23835810491240), (23984295286493, 23984295286496), (24133065949557, 24133065949560),
  (24282121810819, 24282121810822), (24431462205068, 24431462205071), (24581086471449, 24581086471452), (24730993953414, 24730993953417),
  (24881183998678, 24881183998681), (25031655959170, 25031655959173), (25182409190995, 25182409190998), (25333443054381, 25333443054384),
  (25484756913644, 25484756913647), (25636350137140, 25636350137143), (25788222097226, 25788222097229), (25940372170215, 25940372170218),
  (26092799736340, 26092799736343), (26245504179708, 26245504179711), (26398484888266, 26398484888269), (26551741253757, 26551741253760),
  (26705272671685, 26705272671688), (26859078541273, 26859078541276), (27013158265430, 27013158265433), (27167511250711, 27167511250714),
  (27322136907281, 27322136907284)
]

def supportGridRelative1031d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1031d320n128[i.val]!⟩

theorem supportGridValidRelative1031d320n128 : supportGridRelative1031d320n128.Valid (1031/711:ℚ) (1031/711:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2061/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1200811203691/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (832015695957/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6200811203691/5000000000000 : ℝ) ^ (2061/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6200811203691/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2061/640:ℚ)) ⟨6200811203691, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (109887920307/78125000000 : ℝ) ^ (2061/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(109887920307/78125000000:ℚ)) (y:=(3:ℚ)) (p:=(2061/640:ℚ)) ⟨109887920307, 78125000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2061/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13397829/11450000:ℚ),(98485193/42937500:ℚ),(709413/1000000:ℚ),(1200811203691/5000000000000:ℚ),(832015695957/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560670_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000849/2000000000000:ℚ),(65851/100000000:ℚ),(306743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_0_valid : cap_relativeHlawka320Band0BoxCap560670_0.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_0) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000849/2000000000000:ℚ),(306743/100000000:ℚ),(306743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_1_valid : cap_relativeHlawka320Band0BoxCap560670_1.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_1) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998494422561/5000000000000:ℚ),(136909/25000000:ℚ),(61343/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_2_valid : cap_relativeHlawka320Band0BoxCap560670_2.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_2) (p:=(2061/640:ℚ)) (caps:=![⟨(662715873/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000849/2000000000000:ℚ),(306743/100000000:ℚ),(65851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_3_valid : cap_relativeHlawka320Band0BoxCap560670_3.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_3) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999397768349/2000000000000:ℚ),(136909/25000000:ℚ),(13169/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_4_valid : cap_relativeHlawka320Band0BoxCap560670_4.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_4) (p:=(2061/640:ℚ)) (caps:=![⟨(662715873/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998494422561/5000000000000:ℚ),(61343/20000000:ℚ),(136909/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_5_valid : cap_relativeHlawka320Band0BoxCap560670_5.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_5) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996989135061/5000000000000:ℚ),(273793/50000000:ℚ),(273793/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_6_valid : cap_relativeHlawka320Band0BoxCap560670_6.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_6) (p:=(2061/640:ℚ)) (caps:=![⟨(662715873/5000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_7 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999397768349/2000000000000:ℚ),(13169/20000000:ℚ),(136909/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_7_valid : cap_relativeHlawka320Band0BoxCap560670_7.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_7) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(662715873/5000000000000:ℚ)⟩,⟨(662715873/5000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(997205918027/1000000000000:ℚ),(306483/100000000:ℚ),(2542009/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_8_valid : cap_relativeHlawka320Band0BoxCap560670_8.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_8) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1000000000527/1000000000000:ℚ),(306743/100000000:ℚ),(178047/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_9_valid : cap_relativeHlawka320Band0BoxCap560670_9.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_9) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(62325369909/62500000000:ℚ),(2542009/100000000:ℚ),(1423171/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_10_valid : cap_relativeHlawka320Band0BoxCap560670_10.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_10) (p:=(2061/640:ℚ)) (caps:=![⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(28781849163/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560670_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1000000000527/1000000000000:ℚ),(178047/12500000:ℚ),(178047/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560670_11_valid : cap_relativeHlawka320Band0BoxCap560670_11.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560670_11) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(28781849163/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560670 : ChartReplay 128 104 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1031d320n128 (by decide) (1031/711:ℚ) 14758500272797194766036627120916655091876376983857510383756683072839853102075680262340488038257032493838010511143501832660896666660993993768612758804748200638619860148163989378416201698084365584488211965992892703301101865837095307465524720272068772689248925854355317677286662659812257287262011757516093990682743675930279757121036244344301072483918845108219008273170650484497729114981499710471967935672027556454402008836620966785929497961586329180030579408740342772277646175347104248040074592082397808182523674566327408388954228703752631952512509396356404203001126425690791420470924680318988087771984216813075611165787406460974161255170084684462416300739414691392018006250121892205258973707337109770786099913264848563791923752131206895425822225421524124628305678406240187963147652149250260148585426176761715647107198643029907047843615037008589681901247238496439033111903166222344341569598398596293006075880528911587571335317360481739761858960444044071853067709412095440599320786910550139084646280056501221417834571302554857437047188732355202607377379233213993703991020459857142081250244961521743291226467154778500104135834050965391146211167990383432673497121224160240426797559566839488406418468241310791167248299799737036672272592613399209374845557458885464287936079794130737557168444832659600219640780998239954914649808669232811791252391311922204234861237807117877071534313973183339264501797295992980368454649758709236537524618882949074730411865247906181961030662897486975003506065758159631022128361550316415210544448615336042997627708283536291815672084404436936976855446195164088285395024332538499882437447620706479799275845455207139949530405944615626223333649370541684221433380213976614022413913011556345676311145567002466040912658464983691961763168151177533816886384904026794890712881338399835981191199980051398445619911421066338543057701985437249286037072902064624149944628149937642493294382131276931700830890720698058503164747945948688522269017073023288297136326310603088313028860484636848591778258883821796311951621790696795618620380416143887516208965860570799119944184078639685555905646729769712730918347948441718141597683444263510517010587905301524179809198844240578092056024859723192865791453110381596356176565790327604567634197997715356301378850375178438943241193333523542219635258546547331584817292336473695629780973983495266677272095244311803308493980327781113052976079786076383517407797857859390171011714748641820293601762147891067895528547486757106944324306248309834345611196608549405178580251533215153731906027340237870968353847036752076898276905083859774126323379392385709802352804482221047944485575348501681133513913704685473971992889217452295002688778318089385716144888107660 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560670_0,cap_relativeHlawka320Band0BoxCap560670_1,cap_relativeHlawka320Band0BoxCap560670_2,cap_relativeHlawka320Band0BoxCap560670_3,cap_relativeHlawka320Band0BoxCap560670_4,cap_relativeHlawka320Band0BoxCap560670_5,cap_relativeHlawka320Band0BoxCap560670_6,cap_relativeHlawka320Band0BoxCap560670_7,cap_relativeHlawka320Band0BoxCap560670_8,cap_relativeHlawka320Band0BoxCap560670_9,cap_relativeHlawka320Band0BoxCap560670_10,cap_relativeHlawka320Band0BoxCap560670_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560670_0 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490703055825771746456311704261502824585060102707474012878015976979949610294612493732223304364607599041742816691045168461436542169082386842535956981209411024317727768433299705573144510372500326500391019311035194997276799955071325658611181984915585 (-92068928196363208990923/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_1 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490733713064004471886739993224457713247560096926416050966515407102204082792662330709090127352600664667825474502379056047368346758934804007152774808689395321660173136612504709435726671546399076496729984312278899596767660563566254826149248402608257 (-9206973764075159277/2290000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_2 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490834905392409600487231521749156234299265930926784013021974243244191619469096612974826644946299490295313073519197991156788909423346728690565699376213300040622439565493210943717548997260032107989278091924492433121824487508753186370590064771690754 (-230181012932949012807951/57250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_3 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490579437089449717861463521291731056398266657069858300241083221392961544209488099185063531882257448548298845973663975226854359073360534938277876933230241061704887476045192573933425618999024015749563561340231438773948739912263928968661586498912387 (-57541043449642972905249/14312500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_4 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490797033154185363021128688747553279170916399551889671306764606138718023201807712925028779083456373124862166566007403661315734988411455093166495444200628707551348134045416973597293304422784780922868776237966645842778926196289406215778928647827718 (-460357035608319039797697/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_5 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490666798497292787218207575237524004462859488094413281022228370607166559349298652285012636621517395845100770907787302762889963571160462833960718396490947973143378351536157488446094285397135980313225986917006460246319726244353512642956332099027075 (-92067973628179213028859/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_6 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490805055609049660345029948406245832104627303357137081984605199017997283837339889062761377988255763657012318816615246994484124121898153312806153277819497532192494341246162576930901669804868741991474966795487424125441424036736500094366648323633414 (-230179044484528203092049/57250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_7 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490741527143417387740971659973727526704254501794614159075541728332170539368116675328927239838812773044816850788024252214786873843164365349405029626532427207437535835836361369537261274338641277695123185526864377210337351076712826363773229871358083 (-230174855163890027832951/57250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_8 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490615824652585462926395414860698169902497003007362552762767885390213979202090950577610965845457206086804452812520326740189716749085881179653301527884561140038199846422343077874833559277568228742500530434071017067343271137828281511175678721618182 (-460333134505585094178393/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_9 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490688339309542872690526577938335980148335641079216307468345509312153710057778492275472762487324703466314223524744095526680557239139095793842570619119409541738812366721428642366954325111198303432602096280680410824702658275842253878993683825127686 (-230171350914748990929549/57250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_10 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3482984568650399566945657085252010180582339506547427237333732981750118104484868766037625789323434788945813288972305737305711753274422003067667498876967077427798597468332707584252673689667606526066127796892036692371961266052497053749800352629747969 (-91865350267959248953641/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_11 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3486617021606573668444005272032305775532129693944024069079474988366717469991070369167275013080952882311613194014217625784393275823299401266635071417200917116486278048167830224546969224321680703107700102874923513121127568054179144897943951999856897 (-91961157627039871648641/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_12 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3489757890826842415260627654400169863616437975960895559774820331939161249211312649181176181822584489057706655250468476872775759639437463521691842994394124134401617725481207832677677664909158912677274051208175146628125643903793348164924730844885122 (-46021999803088821149757/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_13 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490177116187377881309369433164794242758023253464834363131983967276994532227961676701438248106483599526034656826246864493514238274699068522215418672752368532894374998289521433866586521842245121881987663288502892101395313664576708794227189527179529 (-23013763950703130531691/5725000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_14 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3489471322487817017699308944912395100685414236928442928454451277024415357483751702728408717991521163337002454199548824372593550037765088011547091361635693228725720183197747369889147602190817402198330104297921653158637262420780125073813813546545417 (-89879337045588086967/22363281250000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_15 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3490554640410777017373333284615519809612427021246824014285587737417076025902438192219073011933978756016248467258479949411167884257222290218035930832706295777565394880557068220711741093523896291919123989718335289982940958474889060699529985547165824 (-92065013335764091813641/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_16 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3483591722620830751076088819234220560829747799291987142454613297900743361378632500846167375527746837469173288909787127623014084249614644014331156662590948729143659058995716314231929033240644895228865179392845646696924884184514519475254937247920256 (-5742585255352877627763/1431250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_17 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3486432166534580362418157729682200911553662710783986655700233275185326997107101434467523832502670567606952358180649049994836649941707979439125620394855688622290188490899637113125521232174332622186504964189556973405757236694681939907762312452444288 (-5747267582849543494737/1431250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_18 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3487153067454341955591909436574596903896052060587259135820403132662425981883841950519919397348182404449338609459812733340893572169446790786899658162117410683131629078464564527986173183558289760672619934802896909954278181241181831767942594395701376 (-45987647506512125924361/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560670_19 : ReplayLeaf 104 12 := (decodeReplayLeaf 16 3489894585122716218624132386221108599337296121152739006721611550504462365128532432047677038891302382112908065839727400626352992388496350419602874875994937550698978471416563935254986063351916466211951857679433451660961441585240860852140441399926912 (-9204760443913396413/2290000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560670 : ChartTree 104 12 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560670_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560670_1))
                (.split 1 true
                  (.split 2 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560670_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560670_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560670_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560670_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560670_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560670_7)
                      (.split 1 false
                        (.leaf leaf_relativeHlawka320Band0BoxCap560670_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560670_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560670_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560670_11))
          (.leaf leaf_relativeHlawka320Band0BoxCap560670_12))
        (.leaf leaf_relativeHlawka320Band0BoxCap560670_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560670_14))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560670_15)
            (.leaf leaf_relativeHlawka320Band0BoxCap560670_16))
          (.leaf leaf_relativeHlawka320Band0BoxCap560670_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560670_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560670_19))

private def supportIndex_relativeHlawka320Band0BoxCap560670 {n : ℕ} (start : ℕ) (h : start+n≤104)
    (j : Fin n) : Fin 104 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560670_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560670.support (supportIndex_relativeHlawka320Band0BoxCap560670 0 (by decide) j)).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560670_through104 : ∀ j : Fin 40, ((model_relativeHlawka320Band0BoxCap560670.support (supportIndex_relativeHlawka320Band0BoxCap560670 64 (by decide) j)).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560670 : ∀ j, ((model_relativeHlawka320Band0BoxCap560670.support j).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560670 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560670_through64 a
    rwa [hEq] at hValid
  by_cases ht104 : j.val<104
  · let a : Fin 40 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560670 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560670_through104 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560670_0_valid : leaf_relativeHlawka320Band0BoxCap560670_0.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560670_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_1_valid : leaf_relativeHlawka320Band0BoxCap560670_1.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560670_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_2_valid : leaf_relativeHlawka320Band0BoxCap560670_2.Valid model_relativeHlawka320Band0BoxCap560670 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560670_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_3_valid : leaf_relativeHlawka320Band0BoxCap560670_3.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560670_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_4_valid : leaf_relativeHlawka320Band0BoxCap560670_4.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560670_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_5_valid : leaf_relativeHlawka320Band0BoxCap560670_5.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560670_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_6_valid : leaf_relativeHlawka320Band0BoxCap560670_6.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560670_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_7_valid : leaf_relativeHlawka320Band0BoxCap560670_7.Valid model_relativeHlawka320Band0BoxCap560670 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560670_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_8_valid : leaf_relativeHlawka320Band0BoxCap560670_8.Valid model_relativeHlawka320Band0BoxCap560670 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560670_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_9_valid : leaf_relativeHlawka320Band0BoxCap560670_9.Valid model_relativeHlawka320Band0BoxCap560670 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560670_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_10_valid : leaf_relativeHlawka320Band0BoxCap560670_10.Valid model_relativeHlawka320Band0BoxCap560670 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560670_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_11_valid : leaf_relativeHlawka320Band0BoxCap560670_11.Valid model_relativeHlawka320Band0BoxCap560670 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560670_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_12_valid : leaf_relativeHlawka320Band0BoxCap560670_12.Valid model_relativeHlawka320Band0BoxCap560670 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560670_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_13_valid : leaf_relativeHlawka320Band0BoxCap560670_13.Valid model_relativeHlawka320Band0BoxCap560670 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560670_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_14_valid : leaf_relativeHlawka320Band0BoxCap560670_14.Valid model_relativeHlawka320Band0BoxCap560670 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560670_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_15_valid : leaf_relativeHlawka320Band0BoxCap560670_15.Valid model_relativeHlawka320Band0BoxCap560670 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560670_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_16_valid : leaf_relativeHlawka320Band0BoxCap560670_16.Valid model_relativeHlawka320Band0BoxCap560670 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560670_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_17_valid : leaf_relativeHlawka320Band0BoxCap560670_17.Valid model_relativeHlawka320Band0BoxCap560670 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560670_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_18_valid : leaf_relativeHlawka320Band0BoxCap560670_18.Valid model_relativeHlawka320Band0BoxCap560670 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560670_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560670_19_valid : leaf_relativeHlawka320Band0BoxCap560670_19.Valid model_relativeHlawka320Band0BoxCap560670 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560670) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560670_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560670 : tree_relativeHlawka320Band0BoxCap560670.Valid model_relativeHlawka320Band0BoxCap560670 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560670_0_valid,leaf_relativeHlawka320Band0BoxCap560670_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560670_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560670_3_valid,leaf_relativeHlawka320Band0BoxCap560670_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560670_5_valid,leaf_relativeHlawka320Band0BoxCap560670_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560670_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560670_8_valid,leaf_relativeHlawka320Band0BoxCap560670_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560670_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_14_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560670_15_valid,leaf_relativeHlawka320Band0BoxCap560670_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560670_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560670 (p : ℝ) (hpa : (2061/640 : ℝ)≤p) (hpb : p≤(1031/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13397829/11450000 : ℝ) (98485193/42937500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560670.orders model_relativeHlawka320Band0BoxCap560670.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560670,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560670.orders model_relativeHlawka320Band0BoxCap560670.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560670.orders model_relativeHlawka320Band0BoxCap560670.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560670.caps j).Valid (2061/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560670_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560670.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560670.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560670,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560670.signs i (model_relativeHlawka320Band0BoxCap560670.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560670 p (2061/640 : ℝ) (1031/320:ℚ) (1031/711:ℚ) supportGridRelative1031d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1031d320n128,support_relativeHlawka320Band0BoxCap560670,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560670 valid_relativeHlawka320Band0BoxCap560670
private def cap_relativeHlawka320Band0BoxCap560671_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997205918027/1000000000000:ℚ),(2542009/100000000:ℚ),(306483/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560671_6_valid : cap_relativeHlawka320Band0BoxCap560671_6.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560671_6) (p:=(2061/640:ℚ)) (caps:=![⟨(12352874417/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12352874417/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560671_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000527/1000000000000:ℚ),(178047/12500000:ℚ),(306743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560671_7_valid : cap_relativeHlawka320Band0BoxCap560671_7.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560671_7) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(12352874417/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560671_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(62325369909/62500000000:ℚ),(1423171/100000000:ℚ),(2542009/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560671_9_valid : cap_relativeHlawka320Band0BoxCap560671_9.Valid (2061/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560671_9) (p:=(2061/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28781849163/2500000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(12352874417/10000000000000:ℚ)⟩,⟨(28781849163/2500000000000:ℚ),(28781849163/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560671 : ChartReplay 128 173 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1031d320n128 (by decide) (1031/711:ℚ) 276169157069169150422351165915978641889830490861891150653221857672825514808289693723803459673978444302463343584235113190690974694976660791017903769785926518743033854155973998112086512367507339185374422049009747438461809963612257475529413369585595956210094878491518347667390971573746432942583962905861905183503781045319179351404419043089822609312796831900784163028403753024162264126444410592201240322590225822115861575093462038706166759075415275355076353503051605775613490089130073225643677767101665332484172986130018197747450697874536642879855729967046539660143067260505888412492007242041907554508318397387535486530417903588798821916877901675694508492697745742834772104941662984125456627511809431113295685115448525578867668129215871128998500127729705901493303883350482678779480318268529879729773182576919606320649079057651298997154462987647666215467197483839312229054553993085401672902578088496629812857851097779050683449994183754805901479564671352071536900560364074888961716704590426990971664431364870036852550224382359053228391315794287434698714046710494445921940569382601839106715960088449936264168245395822307542476886144085050260893056471592529884958999669835661049658570165310383252522914290669144045497070926225458071512552343460114581952132670687811187884006778259779890501535556063244892930107849406561628320113740429191280625711986173370479057484502812653453751637092624492646603162299112631079910275591991290988072330545510237237969331210203810435610786179644116734970137416290343925185219269871654325073547729812884529502716352086401576225180731126085286584108634859872025093766090819611112092327613331000216896482827491886455749999641814227016204317099798938031532231613200273851067053580890676036091718690532045343195792957719776324904024211178328838182052316291664779381708937095577498061535896360728668330673608789140493716803166052729419595226626631120146215216408071714732397968578344876898027736171889190571266649149662838245827764292239303970574206149410745550655860190698143724830696715424915222894297183835306988047970386939194338752980129373575331797315294321333294913097091254300389385599900329920790190221917699454169398558271264266301078925891998074322253963684705410029790268497498747758546181499411425850414208225589544844397710176752393389584397179108494038953952658724209289357547220042905985984664866859713324681131206847168119563326632418740971793302923421786986937180516818339187063801878561248891796527700430030606389070312155710809748678347726243506727667177257537573248827902209317649791530101759073226852887162504934446944078102033580111710634463322313741839399611630192101164356905733521110301526307892333831661118172282136754911254227746942029452261789813769667304941007218136575236128137935544640334530326105718422147458718323308292075015982331892299715380631350708957501534075719107953627149918886130894626277712846568276795601050113981699795605969942204930366354745081977992726803183244126519724854902280397195753437956999981513224063705670572952571046381749336012052615961947688032216090244943742051314302768547841498961727681490714789622880813116282357111155228160062068634151332163933662698246207696986691211782871450672820475581850306630874680925180626745308501374927882892776235265879714721327338518434812163733016172410180046835052587726714612672815062297089110155771066926532237363762429391783124298209289535409275329613213014225192172007520830886184222833201273934448223905762499943794734932471722527090042064392934055601460290260441632028797871465603778449075335259910100724220811612515690833424977820040716568087801723980529424797355766669230192105043548907694089077292176880146295927489754014489191389542449255877761623001668303439794383848798416945561435804355795896789939997586916338226933949350814824677401322649557295593471696017084710844482049878333525256816778791208831815524024863780594693660006625007237958519566966820598712151919892705808885453528801083101252079449294930328968002867250347717616383440381719848890620793660039462806999930746445173631660078138783836789354772061685266326665858454729927690806774549867243899717162077753967780948659266928462808014656237582921262124263492802439700415296118327391318070182259560474821259614347704296836873220987303336514107040594543266215389310685588984975863880866838871807348879466014974066746613006155687562588935579700511103754896767087143915530520954813757354600853506167254440046397432579184827882654766989768892624975024353215400204349040836069091042291290419784034 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560670_0,cap_relativeHlawka320Band0BoxCap560670_1,cap_relativeHlawka320Band0BoxCap560670_2,cap_relativeHlawka320Band0BoxCap560670_4,cap_relativeHlawka320Band0BoxCap560670_6,cap_relativeHlawka320Band0BoxCap560670_8,cap_relativeHlawka320Band0BoxCap560671_6,cap_relativeHlawka320Band0BoxCap560671_7,cap_relativeHlawka320Band0BoxCap560670_10,cap_relativeHlawka320Band0BoxCap560671_9,cap_relativeHlawka320Band0BoxCap560670_9,cap_relativeHlawka320Band0BoxCap560670_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560671_0 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490729102757150488548972101553895194073630702323956643771529242952512118415722767093978895334767658546263911842685057572796826588708870518995722081974773363990608609811179130595880116469264932547667770804257743484364279084752583227785132175540353 (-9206961534707421663/2290000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_1 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490663490537007512226672748059948731879700687944423305916846256386116781591999255137448960247984740659249164413640384113835545893623761512730698136824273440191704265822048509321440265703128565420966206882120997904935919655164261757728725307293825 (-46033942419205107073641/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_2 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490797059201116669117334184252446064175100510362939295272014388286799495484447277439317499476741607715642769447311488108490597920814170821064015407330969306773423050702355085378084016418299373993562448964087511231027976263361644346552376252723329 (-460357035233382503747697/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_3 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490832014183026692885248407694500678280656944178897456735941734282864500096211114943446647775817327668150250570478889907022108581929405891011805021565099369001202465662512376047490915973699650726763513765366709231402610528459158187051515476799746 (-460361642460094793584107/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_4 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490627519724774450132506142439594216788372726979334718733035050933013030755634817728117462692527352491882025391231934807399357334978732094592465722609236893856695171940525488587735424791094898697271899994642232087320147168514418416046130716508291 (-460334684342257501765893/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_5 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490802607197499748674790587417123673160328927440392521129295245220341231685672099993251818023220158715251543516305405085086349132559463790472344347198537456335319712869245041644870062342926313218398458125002385568650926543438434335201464488128772 (-92071552450119716833641/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_6 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490675185609196592605798346840416991434196763019652229067296954935123034392542877447933183778970254074005711173228883294144490341036277777740184148441159460153444863345811226099460576533006726439200873619027047095386366041065096779246876624298115 (-460340958525124157897697/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_7 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490885879237117011642079582438998328717562046868883227973381659445555393641115553629523442036736372054883578569938988475884692385241158818052316113739720317542237130534054798474614167913100564309413849324050665767003567703037276057508230109688068 (-18414750317639343543/4580000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_8 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490570034147222017387031685207801375225609465632136956332770485290276842665713885682778338887252007920558456498410188863388183824935305108936203035326317070243401093532850229302162501989327839798177795886915346514195287354829853534303409369075843 (-92065419677449572368859/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_9 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490730092540542479607066800636195289671981812473756288886601679858601512833853839501617066353459496635047202312194088249037596158719965737532613279069172824771881141141019573053188438671046510183944957809306461124950923029514054199151643668689027 (-115087053948302635907373/28625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_10 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490617205139948277279273019136550463914494713567060346925225989570935107616058171052232724197751333917512533130419946359112487913963325525072779523881976695788480671095406310428476367139924975556049240297833306135855957769110078682851131537670275 (-460333321730699357464803/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_11 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490709176854645618478813157548332187662272000432857721009809071118487447697332260457636408773860722395360067426465800278888089060619598110319023770367860901066175113175487625904620708787351282624060749096567338338415290041335885287049295548739844 (-460345442952522653914803/114500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_12 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490818261403258494037094735031629904301854862886290869434150446120129729621280438261723970916060988265657236787042601920956739364241601754372017962438678775535280724094945974985223179219418058996718088195499261077540962863060975198166021481001220 (-115089958088334383645451/28625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_13 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490756321800440614939091074102639622046677966301394183273609961601517667604642756164539443065717983396113976855650361105908039526533152750101011724363401795890058376739753660823150404772077752448983860895301924372935664201093088271027310986621188 (-115087918386865367304549/28625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_14 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3485950298304079545687931631626312084210047945501379966574641957157266342687882587679495735164714478009427273159376991209390123662715735657529189868150713237669450095037964234671746575706467259580928752549698162395218062623190387372261560839401729 (-22985892573100574759199/5725000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_15 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490016849418606671014449905017827692307781504917762194241368748886405826356132988880800214287334375261633187872260661985708369447853265996719405724495210893435466866880701829965422840184047260644469657603660079762605451881311856532498933315367169 (-46025414643226670940243/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_16 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3485496847275712102453189765440949997620554346453185783771379518033179657241530649930496928839244047273790147737534383076132093199516368559088119390721016560863467510481583039066365017774761566506028117165352472422646511872875355131719180347863297 (-22982903181694760175243/5725000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_17 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490290107775698106264242032671826369669994796008757926163297459795169228495750199394691327564140910119010931305431699077797010994262282740098703360264030834189315671196515149367119321244088312818095368664461876401123312717958763858941617546928256 (-92058037369538710124127/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_18 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3489013834185086207144088916737577212209586822813339945928403124099331501167353891931803067201976094848411184631023554674282634815866772187503028061033788502252456666883528159596564270835889982497927145283900837451188505220507850939339509733818496 (-92024373889268986276359/22900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_19 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3487651345251611064459089904206361988597431893417795931738410446318495804742842847734570725335769916312841184225857302786980095458776292707930889047254632015835133059877489535629382512558258726278663235835393925704534295622697429812143985682641158 (-22997109263856677381493/5725000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_20 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490212461873258471218631622673922431856651458208359459296237448764086766044411044065900527060765698718637208145097691850038243116375032262760051975600734972271447442054983037534988988036844587428660223769812714746730285413478972331993072795218177 (-46027993373201204685153/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_21 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490012916331968751789651581083797160964729588967864285717727726525706473203899394968292046870332707858051855243160226185295040277013991399085576992277528909702173867263816493609036436540967410082690749184740541788486220524603020457865541375848710 (-46025362209351308759361/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_22 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490300396313592770904185105332723867307535048972192058836983161415859921072020317454486627568194512476968635890699647915760704835921034554145290406751379909827120638880339670322679818180776247581062690720967839305847626596341666718990483704316034 (-2876822097921347904819/715625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_23 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3488792200845986552864015832336769334961526553184389404482116268930438034671358548116820152560849613488020054940132157594432880040970949999394519249747780331446430072107148686221740672782726177134164233596825025312484251157037328103834235560050818 (-46009264565768054714757/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_24 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3487001995252346768054840329560744030229759376266870688000401508012982117145310900359961258497914244713886178045006397261153872616228257642170898552731608331123844056049686271908798199812719696347628729636479693552645250426648396217590916092498050 (-45985655670663770385153/11450000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560671_25 : ReplayLeaf 173 12 := (decodeReplayLeaf 16 3490803284417715711541775034791009311368009089658532804021862325467556202058439431262073398923962866261117488468537734718864602944381010419681237184878815217036702872540191461343996513351174460525585098383708668553222845803892017499245514460852491 (-46035786675295079339847/11450000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560671 : ChartTree 173 12 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560671_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560671_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560671_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560671_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560671_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560671_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560671_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560671_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560671_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560671_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560671_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560671_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560671_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560671_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560671_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560671_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560671_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560671_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560671_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560671_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560671_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560671_21)))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560671_22)
          (.leaf leaf_relativeHlawka320Band0BoxCap560671_23))
        (.leaf leaf_relativeHlawka320Band0BoxCap560671_24)))
    (.leaf leaf_relativeHlawka320Band0BoxCap560671_25)

private def supportIndex_relativeHlawka320Band0BoxCap560671 {n : ℕ} (start : ℕ) (h : start+n≤173)
    (j : Fin n) : Fin 173 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560671_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560671.support (supportIndex_relativeHlawka320Band0BoxCap560671 0 (by decide) j)).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560671_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560671.support (supportIndex_relativeHlawka320Band0BoxCap560671 64 (by decide) j)).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560671_through173 : ∀ j : Fin 45, ((model_relativeHlawka320Band0BoxCap560671.support (supportIndex_relativeHlawka320Band0BoxCap560671 128 (by decide) j)).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560671 : ∀ j, ((model_relativeHlawka320Band0BoxCap560671.support j).witness).Valid supportGridRelative1031d320n128 (1031/711:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560671 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560671_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560671 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560671_through128 a
    rwa [hEq] at hValid
  by_cases ht173 : j.val<173
  · let a : Fin 45 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560671 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560671_through173 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560671_0_valid : leaf_relativeHlawka320Band0BoxCap560671_0.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560671_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_1_valid : leaf_relativeHlawka320Band0BoxCap560671_1.Valid model_relativeHlawka320Band0BoxCap560671 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560671_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_2_valid : leaf_relativeHlawka320Band0BoxCap560671_2.Valid model_relativeHlawka320Band0BoxCap560671 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560671_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_3_valid : leaf_relativeHlawka320Band0BoxCap560671_3.Valid model_relativeHlawka320Band0BoxCap560671 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560671_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_4_valid : leaf_relativeHlawka320Band0BoxCap560671_4.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560671_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_5_valid : leaf_relativeHlawka320Band0BoxCap560671_5.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560671_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_6_valid : leaf_relativeHlawka320Band0BoxCap560671_6.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560671_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_7_valid : leaf_relativeHlawka320Band0BoxCap560671_7.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560671_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_8_valid : leaf_relativeHlawka320Band0BoxCap560671_8.Valid model_relativeHlawka320Band0BoxCap560671 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560671_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_9_valid : leaf_relativeHlawka320Band0BoxCap560671_9.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560671_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_10_valid : leaf_relativeHlawka320Band0BoxCap560671_10.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560671_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_11_valid : leaf_relativeHlawka320Band0BoxCap560671_11.Valid model_relativeHlawka320Band0BoxCap560671 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560671_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_12_valid : leaf_relativeHlawka320Band0BoxCap560671_12.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560671_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_13_valid : leaf_relativeHlawka320Band0BoxCap560671_13.Valid model_relativeHlawka320Band0BoxCap560671 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560671_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_14_valid : leaf_relativeHlawka320Band0BoxCap560671_14.Valid model_relativeHlawka320Band0BoxCap560671 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560671_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_15_valid : leaf_relativeHlawka320Band0BoxCap560671_15.Valid model_relativeHlawka320Band0BoxCap560671 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560671_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_16_valid : leaf_relativeHlawka320Band0BoxCap560671_16.Valid model_relativeHlawka320Band0BoxCap560671 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560671_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_17_valid : leaf_relativeHlawka320Band0BoxCap560671_17.Valid model_relativeHlawka320Band0BoxCap560671 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560671_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_18_valid : leaf_relativeHlawka320Band0BoxCap560671_18.Valid model_relativeHlawka320Band0BoxCap560671 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560671_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_19_valid : leaf_relativeHlawka320Band0BoxCap560671_19.Valid model_relativeHlawka320Band0BoxCap560671 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560671_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_20_valid : leaf_relativeHlawka320Band0BoxCap560671_20.Valid model_relativeHlawka320Band0BoxCap560671 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560671_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_21_valid : leaf_relativeHlawka320Band0BoxCap560671_21.Valid model_relativeHlawka320Band0BoxCap560671 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560671_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_22_valid : leaf_relativeHlawka320Band0BoxCap560671_22.Valid model_relativeHlawka320Band0BoxCap560671 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560671_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_23_valid : leaf_relativeHlawka320Band0BoxCap560671_23.Valid model_relativeHlawka320Band0BoxCap560671 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560671_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_24_valid : leaf_relativeHlawka320Band0BoxCap560671_24.Valid model_relativeHlawka320Band0BoxCap560671 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560671_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560671_25_valid : leaf_relativeHlawka320Band0BoxCap560671_25.Valid model_relativeHlawka320Band0BoxCap560671 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560671) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560671_25 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560671 : tree_relativeHlawka320Band0BoxCap560671.Valid model_relativeHlawka320Band0BoxCap560671 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560671_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560671_1_valid,leaf_relativeHlawka320Band0BoxCap560671_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560671_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560671_4_valid,leaf_relativeHlawka320Band0BoxCap560671_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560671_6_valid,leaf_relativeHlawka320Band0BoxCap560671_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560671_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560671_9_valid,leaf_relativeHlawka320Band0BoxCap560671_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560671_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560671_12_valid,leaf_relativeHlawka320Band0BoxCap560671_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560671_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560671_15_valid,leaf_relativeHlawka320Band0BoxCap560671_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560671_17_valid,leaf_relativeHlawka320Band0BoxCap560671_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560671_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560671_20_valid,leaf_relativeHlawka320Band0BoxCap560671_21_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560671_22_valid,leaf_relativeHlawka320Band0BoxCap560671_23_valid⟩,leaf_relativeHlawka320Band0BoxCap560671_24_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560671_25_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560671 (p : ℝ) (hpa : (2061/640 : ℝ)≤p) (hpb : p≤(1031/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13397829/11450000 : ℝ) (98485193/42937500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560671.orders model_relativeHlawka320Band0BoxCap560671.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560671,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560671.orders model_relativeHlawka320Band0BoxCap560671.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560671.orders model_relativeHlawka320Band0BoxCap560671.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560671.caps j).Valid (2061/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560670_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560671_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560671_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560671_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560670_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560671.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560671.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560671,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560671.signs i (model_relativeHlawka320Band0BoxCap560671.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560671 p (2061/640 : ℝ) (1031/320:ℚ) (1031/711:ℚ) supportGridRelative1031d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1031d320n128,support_relativeHlawka320Band0BoxCap560671,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560671 valid_relativeHlawka320Band0BoxCap560671
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2061/640 : ℝ)≤p) (hb : p≤(1031/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13397829/11450000 : ℝ) (98485193/42937500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560670 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560671 p ha hb X h he ht

#print axioms solution
