-- Prove2me | solution 1 for Hlawka330.b3r47
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:00:39.113234+00:00
-- url     : https://prove2.me/submissions/babcfa26-8e38-49ae-9d7f-ffa1c0bb27b4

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

def gridExponentsRelative557d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219910405829, 10219910405832), (10441188611996, 10441188611999), (10663822207784, 10663822207787),
  (10887799079219, 10887799079222), (11113107397702, 11113107397705), (11339735609234, 11339735609237), (11567672424198, 11567672424201),
  (11796906807660, 11796906807663), (12027427970157, 12027427970160), (12259225358934, 12259225358937), (12492288649620, 12492288649623),
  (12726607738292, 12726607738295), (12962172733924, 12962172733927), (13198973951186, 13198973951189), (13437001903578, 13437001903581),
  (13676247296874, 13676247296877), (13916701022864, 13916701022867), (14158354153380, 14158354153383), (14401197934570, 14401197934573),
  (14645223781439, 14645223781442), (14890423272610, 14890423272613), (15136788145313, 15136788145316), (15384310290587, 15384310290590),
  (15632981748673, 15632981748676), (15882794704607, 15882794704610), (16133741483976, 16133741483979), (16385814548861, 16385814548864),
  (16639006493928, 16639006493931), (16893310042679, 16893310042682), (17148718043845, 17148718043848), (17405223467921, 17405223467924),
  (17662819403824, 17662819403827), (17921499055691, 17921499055694), (18181255739781, 18181255739784), (18442082881498, 18442082881501),
  (18703974012527, 18703974012530), (18966922768061, 18966922768064), (19230922884141, 19230922884144), (19495968195076, 19495968195079),
  (19762052630966, 19762052630969), (20029170215304, 20029170215307), (20297315062660, 20297315062663), (20566481376443, 20566481376446),
  (20836663446748, 20836663446751), (21107855648260, 21107855648263), (21380052438240, 21380052438243), (21653248354566, 21653248354569),
  (21927438013851, 21927438013854), (22202616109608, 22202616109611), (22478777410479, 22478777410482), (22755916758527, 22755916758530),
  (23034029067567, 23034029067570), (23313109321562, 23313109321565), (23593152573061, 23593152573064), (23874153941689, 23874153941692),
  (24156108612675, 24156108612678), (24439011835439, 24439011835442), (24722858922203, 24722858922206), (25007645246657, 25007645246660),
  (25293366242657, 25293366242660), (25580017402965, 25580017402968), (25867594278019, 25867594278022), (26156092474747, 26156092474750),
  (26445507655408, 26445507655411)
]

def supportGridRelative557d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative557d160n64[i.val]!⟩

theorem supportGridValidRelative557d160n64 : supportGridRelative557d160n64.Valid (557/397:ℚ) (557/397:ℚ) := by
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
private def cap_relativeHlawka330Band3Box0470_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_0_valid : cap_relativeHlawka330Band3Box0470_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_1_valid : cap_relativeHlawka330Band3Box0470_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_2_valid : cap_relativeHlawka330Band3Box0470_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_2) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_3_valid : cap_relativeHlawka330Band3Box0470_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_3) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_4_valid : cap_relativeHlawka330Band3Box0470_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_5_valid : cap_relativeHlawka330Band3Box0470_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_5) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(30103/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_6_valid : cap_relativeHlawka330Band3Box0470_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_6) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(40884913/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9989166170453/10000000000000:ℚ),(517059/50000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_7_valid : cap_relativeHlawka330Band3Box0470_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_7) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(14881593069/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14881593069/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1995852577873/2000000000000:ℚ),(1689159/100000000:ℚ),(152273/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_8_valid : cap_relativeHlawka330Band3Box0470_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_8) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(40884913/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622787450691/625000000000:ℚ),(586089/25000000:ℚ),(83529/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_9_valid : cap_relativeHlawka330Band3Box0470_9.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_9) (p:=(139/40:ℚ)) (caps:=![⟨(14881593069/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14881593069/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_10_valid : cap_relativeHlawka330Band3Box0470_10.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_10) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_11_valid : cap_relativeHlawka330Band3Box0470_11.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_11) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0470_12 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0470_12_valid : cap_relativeHlawka330Band3Box0470_12.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0470_12) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0470 : ChartReplay 64 149 13 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative557d160n64 (by decide) (557/397:ℚ) 145781288343149685878065571741692489990103937224623957965043695722107392064229846268241303153745792981928792097212158186442286670762994870468131018916875971371066602981919218363382159732406046239991809774598421830316780159472550421558776104070272459564067859802550672793936116704333847888075387195666517597604590891506234765764434725273153376417413453346799605814362776619260541708451307033399540966334605893449065448334223779253714922926898029629756625139260481684867425480805541693139870518005488832523438088514077333674698609820503988749024747154563643893301441153279851916356136212999628798707782744922668634572061905878845411450261713128417764482805630160911965253025076740486305739623777496582934461300961957551858332812783127073189317030504607291364737255709537103799198523167393293243665248633398649422947251648950725853054325440317687087963764412542260213222761328566759802739395254450319915102172430721628099033176003261543169445848132359264016123090608569609351101734970277211222922116295008748150503825401545755917967628716706412504366064510823150869064986715673333078732931701344490063653299901569843330912981352486352904712232750173543037686024538278202510274761624999732964236372461973499184006220808312232836876818419437623632512034226153819259770594725549083067913018817561383431636229766077630101343142294031165694142517937826617201499174766126626503677471862678705701307407679092516669883794365576238866004477428710250786623228895377524182598560599371757613764779708565956790920091189747771111466562632902561207184896232830007458134936784658659487106931058498411988353973823083893018457887441073865049152317574868115823249036827881776641915228191010046289664148621083423323897597643985191608828504363187100289170465249634410591006797080708595266168505519284880750728308620911706557618370344820602387656896898684873208207122580163177765896567090666836793389136681938237672285901076677385405048129892816956765475323211135814949934247885223657497452611741834674869614030197789938927083830975134254043360436088065158270615248619525396860190952682354500540657493001799650085789774570278311623274353546630921422775669321240106572719810629190520979225466802944826600571550891981610863663828517745876349553000913228199801496396214930955383813495911561598570461739711647685381364576199611103336872354056756535349120894471202935013237852346939426380417820743533743363027194831724653333377925881615694439308574371212889753460021644073035045553753569614869628493681469753415157465087101995189664665796873874587759685426928481608943560674741240606799754099238167890769541202786656360305795852905571260100765984855583513352019211878939077197377272076249133317673746055798583311717154930459510247173551296592932573577976977351670051190421902671787779949151467499329404365396779127281427588973597765282647131871886259681822816156719243098356031847332074799704423259690435084259726968165799914776529223799355497202934241992294211949350569811027233131403905181038965712281461140306382202974586434504481609757319667379159926440395611655068495191467065479704487290014272844509367842186042967770752324700122279310136087259058997258939715581204009189430576204832490559346716857557923844615889566089464185980213874954179604113601104355345151151290724057616894531891829039478177594778380484525992754031475706501372360966767978436280600115423250045236747206481071328894192613603966578756947000299141802130973165430810233870903748917718283661418708748641481632759880443473028750390595671861538838727198092234701535680544576878523710170007796828469242873804897508943333419022015410908735249376488789912125010784298341944692271178439815672521731100590091221878189310391744103003662262516468059808822180696524297899789632431664744726808059570404398130092550063449136998540073785562919511383236820303857681990942129621634234440584359587332249536481245359026251146598607 j.val
  caps := ![cap_relativeHlawka330Band3Box0470_0,cap_relativeHlawka330Band3Box0470_1,cap_relativeHlawka330Band3Box0470_2,cap_relativeHlawka330Band3Box0470_3,cap_relativeHlawka330Band3Box0470_4,cap_relativeHlawka330Band3Box0470_5,cap_relativeHlawka330Band3Box0470_6,cap_relativeHlawka330Band3Box0470_7,cap_relativeHlawka330Band3Box0470_8,cap_relativeHlawka330Band3Box0470_9,cap_relativeHlawka330Band3Box0470_10,cap_relativeHlawka330Band3Box0470_11,cap_relativeHlawka330Band3Box0470_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0470_0 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977127311375845265299998820437649995522472630275240619522606637444901123750172460889422393430557696441553337694431965800743102887715102509175448517492871646108368316383490444927721446200697166826749962053200592755412715343043257809918842352804096 (-457643027033654625877419/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_1 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977236187549007052323144559552695173934184307304622447224748302293060596311017859473750189972991868500127259573198352907663861450560565882330142476594592747072722089702066435464642640803032006561483437376124677480941931084234705561442820304773376 (-228827774155142219875353/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_2 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3963950846011710526196832912217279672868277496157756841139711420002661807090284741539457099339096394523642286139129873582857539658429881906351641090376713551990754356651869502903013643532985599360536737063859025857201067832898792432779290710442114 (-228063412111153353330897/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_3 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3975779122207697476044295985782868722393694835329566211204545671549170664715950174147643890753295391416122812574496757152758141760572676039098784829288932256665724913833152059495141930819937046345492613459601108891413371247126543699070055844782341 (-457487891032697741135787/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_4 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976963189661230521688952694485237061603936535026897423155554854480839995510070687000199114843491750625824236436716162709391828594231254143726923425444086762194102923398479528526041481408043940016786579858575699072875634886132365147394350585061633 (-1830496559466783673184691/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_5 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976320116972428267396983409783830160241028998615353129310201640759553268791950507848818401194148158045402260110279049932380456726995102782227346344796176372386262528519084144688024316035363191756782527839331536902075430901367308428251736111558784 (-457550145306706413660081/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_6 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976959490996974096646456406042734725202149483720337285893670986904991183053307059191305858328286039200998955504307053896826825941990800323963548831084792244805524494872478663877605676778216584357225309847232197781919040829105367001705337595732225 (-73219794334723809291/15985000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_7 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977240954137449604666546059419383136044532711636103041101202249323359581996718512167731978383940681130196988449281301219456444117368715997208159489923282652375561643672759739742478094596436399423584031221744595164551149537354514845742639210930433 (-114414027770383435215357/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_8 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3975832752839405891033571472106311092083693475938998114587020584976926575371370683425885643048236598813545782551067954286128486829151113971937512653405135197207086825522214416141563854873513728715117265159819304874255638952414533297030851326484737 (-3659952506487024089787897/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_9 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977092330347004347684703083825466183803819552850052925476098302950946936702461816871153602673714893679063161680823333763836134931841084096431670368946006013617855676971813417277018164363676968602496059105645455242313618793840403462980163023577216 (-114409749977777061910761/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_10 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976149197008722156726794586200518047463136797325572862500714835219540628231750007234689742111389267214747819429234209409502373709827156579903876171392209832699394214040123933132765591829604115612015234516752461229835728521738486236345916087443713 (-3660243919700342495993529/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_11 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3975941707153361561749134556039936824348069399368933238817989090677111943258386306780672601566720182861910808901191237402519443313301797675455827931869870219883647250099721175297046398321039387297472889639243964122132150392709860839121560556843136 (-3660052764197050914637911/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_12 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976727126322147249188347708209699920918725070352968855740161183492181529901650780309195423868079733008165953548906234186849597576158768557714933779746940144012330416196938872355490297187180989445782245678369515894860312439169008126116141739909377 (-3660775820545800371631441/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_13 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976587358488370206783192908684088722661229875187631940795494374369489915576150356178179747305300482725296344815515769367940270317329521015778266336863962614504849323366946466963669015713510700950218191738821252267823234661616976170153770232524928 (-3660647105267775508282293/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_14 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977049066393984571397726971808388047738367871286667007078839677372593163552071222640741174308732962463645813761779922903090109629567649774968710847398712886072465802567448996334970880547042712124241570542141897971097949005118412376352983272804482 (-457634017743216552898287/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_15 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3975773600258245061119419160610824964527440218567240150969498347857114659877666078792711171632956123561810417473653254862003247170996861547124573666641169265525001121463624694441988596120273974870880108760409548938549340708822701627355331600949504 (-228743629634334410693397/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_16 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3976439333777347110292452652395199532882733546723807886454459506600498553821393289493939588765756220452938840272012165652946007837282307449155553715557460553617818597193752519145811316689068961869071154772227738444649863626921941927947141515944192 (-3660510838361254513357293/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_17 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977224805039995208094389890276314463741092519862195097662164537866967921938579521017390604844469906551001570298306892864346723578654749084286614890228289556323932505431598642982061884071297479734743599153426721552500940060672548586397052515754240 (-3661233916487172182362941/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0470_18 : ReplayLeaf 149 13 := (decodeReplayLeaf 16 3977047086827199847477958999309295008154108155566684632650662676778927664008635914301238434662545545991635628597505139262742333526105896178530495290631018054191722191447511172668391488834741403876220649080898825196650873895133660767932559019704450 (-18305351616243432759/3996250000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0470 : ChartTree 149 13 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0470_0)
          (.leaf leaf_relativeHlawka330Band3Box0470_1))
        (.leaf leaf_relativeHlawka330Band3Box0470_2))
      (.leaf leaf_relativeHlawka330Band3Box0470_3))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0470_4)
              (.leaf leaf_relativeHlawka330Band3Box0470_5))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0470_6)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0470_7)
                  (.leaf leaf_relativeHlawka330Band3Box0470_8)))
              (.leaf leaf_relativeHlawka330Band3Box0470_9)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0470_10)
              (.leaf leaf_relativeHlawka330Band3Box0470_11))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0470_12)
              (.leaf leaf_relativeHlawka330Band3Box0470_13))))
        (.leaf leaf_relativeHlawka330Band3Box0470_14))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0470_15)
            (.leaf leaf_relativeHlawka330Band3Box0470_16))
          (.leaf leaf_relativeHlawka330Band3Box0470_17))
        (.leaf leaf_relativeHlawka330Band3Box0470_18)))

private def supportIndex_relativeHlawka330Band3Box0470 {n : ℕ} (start : ℕ) (h : start+n≤149)
    (j : Fin n) : Fin 149 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0470_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0470.support (supportIndex_relativeHlawka330Band3Box0470 0 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0470_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0470.support (supportIndex_relativeHlawka330Band3Box0470 64 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0470_through149 : ∀ j : Fin 21, ((model_relativeHlawka330Band3Box0470.support (supportIndex_relativeHlawka330Band3Box0470 128 (by decide) j)).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0470 : ∀ j, ((model_relativeHlawka330Band3Box0470.support j).witness).Valid supportGridRelative557d160n64 (557/397:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0470 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0470_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0470 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0470_through128 a
    rwa [hEq] at hValid
  by_cases ht149 : j.val<149
  · let a : Fin 21 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0470 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0470_through149 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0470_0_valid : leaf_relativeHlawka330Band3Box0470_0.Valid model_relativeHlawka330Band3Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0470_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_1_valid : leaf_relativeHlawka330Band3Box0470_1.Valid model_relativeHlawka330Band3Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0470_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_2_valid : leaf_relativeHlawka330Band3Box0470_2.Valid model_relativeHlawka330Band3Box0470 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0470_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_3_valid : leaf_relativeHlawka330Band3Box0470_3.Valid model_relativeHlawka330Band3Box0470 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0470_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_4_valid : leaf_relativeHlawka330Band3Box0470_4.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0470_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_5_valid : leaf_relativeHlawka330Band3Box0470_5.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0470_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_6_valid : leaf_relativeHlawka330Band3Box0470_6.Valid model_relativeHlawka330Band3Box0470 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0470_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_7_valid : leaf_relativeHlawka330Band3Box0470_7.Valid model_relativeHlawka330Band3Box0470 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0470_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_8_valid : leaf_relativeHlawka330Band3Box0470_8.Valid model_relativeHlawka330Band3Box0470 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0470_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_9_valid : leaf_relativeHlawka330Band3Box0470_9.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0470_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_10_valid : leaf_relativeHlawka330Band3Box0470_10.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0470_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_11_valid : leaf_relativeHlawka330Band3Box0470_11.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0470_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_12_valid : leaf_relativeHlawka330Band3Box0470_12.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0470_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_13_valid : leaf_relativeHlawka330Band3Box0470_13.Valid model_relativeHlawka330Band3Box0470 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0470_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_14_valid : leaf_relativeHlawka330Band3Box0470_14.Valid model_relativeHlawka330Band3Box0470 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0470_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_15_valid : leaf_relativeHlawka330Band3Box0470_15.Valid model_relativeHlawka330Band3Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0470_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_16_valid : leaf_relativeHlawka330Band3Box0470_16.Valid model_relativeHlawka330Band3Box0470 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0470_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_17_valid : leaf_relativeHlawka330Band3Box0470_17.Valid model_relativeHlawka330Band3Box0470 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0470_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0470_18_valid : leaf_relativeHlawka330Band3Box0470_18.Valid model_relativeHlawka330Band3Box0470 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0470) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0470_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0470 : tree_relativeHlawka330Band3Box0470.Valid model_relativeHlawka330Band3Box0470 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0470_0_valid,leaf_relativeHlawka330Band3Box0470_1_valid⟩,leaf_relativeHlawka330Band3Box0470_2_valid⟩,leaf_relativeHlawka330Band3Box0470_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0470_4_valid,leaf_relativeHlawka330Band3Box0470_5_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0470_6_valid,⟨leaf_relativeHlawka330Band3Box0470_7_valid,leaf_relativeHlawka330Band3Box0470_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0470_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0470_10_valid,leaf_relativeHlawka330Band3Box0470_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0470_12_valid,leaf_relativeHlawka330Band3Box0470_13_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0470_14_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0470_15_valid,leaf_relativeHlawka330Band3Box0470_16_valid⟩,leaf_relativeHlawka330Band3Box0470_17_valid⟩,leaf_relativeHlawka330Band3Box0470_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0470 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(557/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0470.orders model_relativeHlawka330Band3Box0470.signs := by
    simpa only [model_relativeHlawka330Band3Box0470,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0470.orders model_relativeHlawka330Band3Box0470.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0470.orders model_relativeHlawka330Band3Box0470.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0470.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0470_0_valid
    · exact cap_relativeHlawka330Band3Box0470_1_valid
    · exact cap_relativeHlawka330Band3Box0470_2_valid
    · exact cap_relativeHlawka330Band3Box0470_3_valid
    · exact cap_relativeHlawka330Band3Box0470_4_valid
    · exact cap_relativeHlawka330Band3Box0470_5_valid
    · exact cap_relativeHlawka330Band3Box0470_6_valid
    · exact cap_relativeHlawka330Band3Box0470_7_valid
    · exact cap_relativeHlawka330Band3Box0470_8_valid
    · exact cap_relativeHlawka330Band3Box0470_9_valid
    · exact cap_relativeHlawka330Band3Box0470_10_valid
    · exact cap_relativeHlawka330Band3Box0470_11_valid
    · exact cap_relativeHlawka330Band3Box0470_12_valid
  have hExtra : model_relativeHlawka330Band3Box0470.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0470.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0470,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0470.signs i (model_relativeHlawka330Band3Box0470.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0470 p (139/40 : ℝ) (557/160:ℚ) (557/397:ℚ) supportGridRelative557d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative557d160n64,support_relativeHlawka330Band3Box0470,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0470 valid_relativeHlawka330Band3Box0470
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(557/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0470 p ha hb X h he ht

#print axioms solution
